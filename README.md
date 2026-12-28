# Lean 4 Formalization, Conditional Modular Reduction, and Boundary Analysis of the MSJS Framework for the Collatz Conjecture (Parts 1–92, v4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25430360.svg)](https://doi.org/10.5281/zenodo.25430360)
![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1-blue)
![Comparator](https://img.shields.io/badge/Lean_Comparator-6%2F6_Checkers_Passed-brightgreen)

## Overview & Open Conjecture Clarification

The **Collatz Conjecture** remains an open mathematical problem globally; no unconditional proof is claimed in this release (**v4**).

This repository archives the formal Lean 4 artifacts and bilingual technical documentation for the **MSJS Framework**:
1. **Comparator-Verified Core Suite (4 Theorems):** Independently verified in **Lean Comparator Live** across all 6 independent kernel checkers (`nanoda`, `lean4lean`, `con-ron`, `con-leche`, `Lean paranoid`, and `Lean default`) with zero `sorry` and accepted under Comparator's permitted-axioms policy.
2. **Extended Primary Source (Parts 1–92):** Comprehensive 92-part Lean 4 formalization covering linear delta laws (`k + 1`), decimal scale invariance (`mod 10^n`), binary backbone (`2^m`) and Bridge-5 collapse, Mersenne cycle-chain multiplicative bounds, generalized residue tree lifting, and computable affine sieves at depths 8 (`92.58%`) and 12 (`94.48%`), under ongoing full-build audit on Lean `v4.37.1`.

> **Note:** The hypothesis of the odd-restricted conditional reduction theorem (`msjs_odd_non_uniform_descent_implies_collatz`) is mathematically equivalent to the open content of the conjecture itself; thus, it constitutes a **machine-checked conditional reduction** rather than an unconditional proof.

---

## Repository Contents & SHA-256 Fingerprints

| File | Description | SHA-256 Hash |
| :--- | :--- | :--- |
| `MSJS_Challenge_ver4.lean` | Standalone 4-theorem challenge interface for independent verification | `a22da037d2e4fc737bb5b88ae3ae3dee02376a329dd36f1b918bbf1c010905df` |
| `MSJS_Verified_Core_ver4.lean` | Core proofs verified across 6/6 checkers in Lean Comparator Live | `093483c0a017a1ded6e683d52e055cdf6e7ea1cb5dbece67e2a6a0da07996016` |
| `MSJS_Grand_Unified_Formalization_Parts1_92_ver4.lean` | Extended 92-part formalization source artifact (Lean 4 `v4.37.1`) | `d1fe5dd5e6ed37f06e3496aa47ddd5b42a7492689c21d1574ffb6178a5918f9c` |
| `MSJS_Technical_Note_Lean4_Parts1_92_ver4_EN.pdf` | Revised English Technical Note | — |
| `MSJS_Technical_Note_Lean4_Parts1_92_ver4_AR.pdf` | Revised Arabic Technical Note (المذكرة التقنية العربية) | — |

---

## Citation

If you reference this formalization or the MSJS Framework, please cite:

```bibtex
@software{soubeh_2026_msjs_lean4_v4,
  author       = {Soubeh, Mahmoud},
  title        = {{Lean 4 Formalization, Conditional Modular Reduction, and Boundary Analysis of the MSJS Framework for the Collatz Conjecture (Parts 1--92, v4)}},
  month        = dec,
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v4},
  doi          = {10.5281/zenodo.25430360},
   url          = {https://doi.org/10.5281/zenodo.25430360}
}
```
