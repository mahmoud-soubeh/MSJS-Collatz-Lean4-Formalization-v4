namespace MSJS_Challenge

def F1 (k : Nat) : Nat := 1 + 2 * k
def F2 (k : Nat) : Nat := 4 + 6 * k
def F3 (k : Nat) : Nat := 2 + 3 * k

def collatz_step (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def collatz_iter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => collatz_iter t (collatz_step n)

theorem collatz_step_pos (n : Nat) (h : 0 < n) : 0 < collatz_step n := by
  unfold collatz_step; split <;> omega

theorem collatz_iter_pos (t n : Nat) (h : 0 < n) : 0 < collatz_iter t n := by
  induction t generalizing n with
  | zero => exact h
  | succ k ih => simp only [collatz_iter]; exact ih (collatz_step n) (collatz_step_pos n h)

theorem collatz_iter_add (t1 t2 n : Nat) :
    collatz_iter (t1 + t2) n = collatz_iter t2 (collatz_iter t1 n) := by
  induction t1 generalizing n with
  | zero => simp [collatz_iter]
  | succ k ih =>
    have h1 : k + 1 + t2 = (k + t2) + 1 := by omega
    rw [h1]; simp only [collatz_iter]; exact ih (collatz_step n)

theorem msjs_delta_law (k : Nat) : F3 k - F1 k = k + 1 := by
  unfold F3 F1; omega

theorem msjs_mersenne_chain_step (k m : Nat) (hk : k ≥ 1) (hm : m ≥ 1) :
    collatz_step (2 ^ k * m - 1) = 2 ^ (k - 1) * (3 * m) - 1 := by
  have h2k : 2 ^ k = 2 * (2 ^ (k - 1)) := by
    cases k with
    | zero => omega
    | succ d => simp [Nat.pow_succ, Nat.mul_comm]
  have hp_pos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
  rw [h2k]
  generalize 2 ^ (k - 1) = p at hp_pos ⊢
  have h_pm : p * m ≥ 1 := Nat.mul_pos hp_pos hm
  have h_assoc : 2 * p * m = 2 * (p * m) := Nat.mul_assoc 2 p m
  have h_odd : (2 * p * m - 1) % 2 = 1 := by
    rw [h_assoc]; generalize p * m = pm at h_pm; omega
  unfold collatz_step
  simp only [h_odd, ↓reduceIte]
  have h_comm : p * (3 * m) = 3 * (p * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 3, Nat.mul_assoc]
  have h_alg : 3 * (2 * p * m - 1) + 1 = 2 * (p * (3 * m) - 1) := by
    rw [h_assoc, h_comm]; generalize p * m = pm at h_pm; omega
  rw [h_alg, Nat.mul_div_cancel_left _ (by decide)]

theorem msjs_mersenne_wave_exact (k m : Nat) (hm : m ≥ 1) :
    collatz_iter k (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k generalizing m with
  | zero => simp [collatz_iter]
  | succ d ih =>
    simp only [collatz_iter]
    rw [msjs_mersenne_chain_step (d + 1) m (by omega) hm]
    simp only [Nat.add_sub_cancel]
    have h3m : 3 * m ≥ 1 := by omega
    rw [ih (3 * m) h3m]
    rw [Nat.pow_succ, Nat.mul_assoc]

theorem msjs_all_ones_residue_never_contracts_at_depth_D (D : Nat) (hD : D ≥ 1) :
    collatz_iter D (2 ^ D - 1) > 2 ^ D - 1 := by
  have h_eq : 2 ^ D - 1 = 2 ^ D * 1 - 1 := by simp
  rw [h_eq, msjs_mersenne_wave_exact D 1 (by omega)]
  have h_lt : 2 ^ D < 3 ^ D := Nat.pow_lt_pow_left (by omega) (by omega)
  have h2_pos : 1 ≤ 2 ^ D := Nat.pow_pos (by omega)
  omega

theorem msjs_odd_non_uniform_descent_implies_collatz
    (h_odd_descent : ∀ n : Nat, n ≥ 3 → n % 2 = 1 → ∃ t : Nat, collatz_iter t n < n) :
    ∀ n : Nat, n ≥ 1 → ∃ t : Nat, collatz_iter t n = 1 := by
  suffices h_bound : ∀ B n : Nat, n ≤ B → n ≥ 1 → ∃ t : Nat, collatz_iter t n = 1 from
    fun n hn => h_bound n n (Nat.le_refl n) hn
  intro B
  induction B with
  | zero => intro n hle hn; omega
  | succ b ih =>
    intro n hle hn
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, rfl⟩
    · by_cases hn_even : n % 2 = 0
      · obtain ⟨t1, ht1⟩ := ih (n / 2) (by omega) (by omega)
        have h_step : collatz_step n = n / 2 := by
          unfold collatz_step
          have h_not_odd : ¬(n % 2 = 1) := by omega
          simp only [h_not_odd, ↓reduceIte]
        refine ⟨1 + t1, ?_⟩
        rw [collatz_iter_add]
        have h1 : collatz_iter 1 n = n / 2 := by simp only [collatz_iter]; exact h_step
        rw [h1, ht1]
      · obtain ⟨t1, ht1⟩ := h_odd_descent n (by omega) (by omega)
        have hn1_pos : collatz_iter t1 n ≥ 1 := collatz_iter_pos t1 n hn
        obtain ⟨t2, ht2⟩ := ih (collatz_iter t1 n) (by omega) hn1_pos
        refine ⟨t1 + t2, ?_⟩
        rw [collatz_iter_add, ht2]

end MSJS_Challenge
