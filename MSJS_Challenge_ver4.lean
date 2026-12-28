namespace MSJS_Challenge

def F1 (k : Nat) : Nat := 1 + 2 * k
def F2 (k : Nat) : Nat := 4 + 6 * k
def F3 (k : Nat) : Nat := 2 + 3 * k

def collatz_step (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def collatz_iter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => collatz_iter t (collatz_step n)

theorem msjs_delta_law (k : Nat) : F3 k - F1 k = k + 1 := by sorry

theorem msjs_mersenne_wave_exact (k m : Nat) (hm : m ≥ 1) :
    collatz_iter k (2 ^ k * m - 1) = 3 ^ k * m - 1 := by sorry

theorem msjs_all_ones_residue_never_contracts_at_depth_D (D : Nat) (hD : D ≥ 1) :
    collatz_iter D (2 ^ D - 1) > 2 ^ D - 1 := by sorry

theorem msjs_odd_non_uniform_descent_implies_collatz
    (h_odd_descent : ∀ n : Nat, n ≥ 3 → n % 2 = 1 → ∃ t : Nat, collatz_iter t n < n) :
    ∀ n : Nat, n ≥ 1 → ∃ t : Nat, collatz_iter t n = 1 := by sorry

end MSJS_Challenge
