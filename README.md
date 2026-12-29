# Lean 4 Formalization, Conditional Modular Reduction, and Boundary Analysis of the MSJS Framework for the Collatz Conjecture (Parts 1–92, v4)

DOI: [10.5281/zenodo.25430360](https://doi.org/10.5281/zenodo.25430360)

## Overview & Open Conjecture Clarification

The Collatz Conjecture remains an open mathematical problem; **no unconditional proof is claimed in this release (v4).**

This repository archives Lean 4 artifacts and bilingual technical documentation for the MSJS framework:

1. **Core suite (4 statements).** `MSJS_Challenge_ver4.lean` and `MSJS_Verified_Core_ver4.lean` were accepted by Lean Comparator Live on Lean v4.37.1 (no `sorry`; accepted under Comparator's permitted-axioms policy). Comparator checks the formal statements as written, not the intended mathematics.
2. **Extended source (Parts 1–92).** A large Lean 4 file covering linear delta laws (k+1), decimal scale invariance (mod 10^n), the binary backbone (2^m) and Bridge-5 collapse, a generalized residue tree, and exact surviving-residue counts at depth 8 (19 of 256, i.e. 92.58% contract) and depth 12 (226 of 4096, i.e. 94.48% contract). This file is **under audit**: it has been checked in parts on Lean v4.37.1 (Lean Web), but the complete file has not been built to completion there, and a set of computationally heavy declarations has not yet been checked.

**Note.** The hypothesis of the conditional reduction theorem (`msjs_odd_non_uniform_descent_implies_collatz`) is equivalent to the open content of the conjecture. The result is therefore a machine-checked *conditional* reduction, not a proof.

## Erratum

Two statements that appeared in an earlier commit of the 92-part file in this repository, `msjs_cycle_chain_multiplicative_bound` and `msjs_global_k_cycle_contraction_theorem`, do not hold in general and were removed. Examples: the chain 3 → 1 has R = 2, V = 5 and 2^5·1 > 3^2·3; and for n = 7, 3^5 ≤ 2^8 but the value after 8 steps is 8 > 7. In the current file, `msjs_well_founded_descent_from_k_cycle_contraction` takes the descent statement (a chain ending below n) as an explicit hypothesis. The same statement appears as Equation 3 in the ver4 technical notes and is withdrawn; corrected notes will follow.

## Repository Contents & SHA-256 Fingerprints

| File | Description | SHA-256 |
|---|---|---|
| `MSJS_Challenge_ver4.lean` | Standalone 4-statement challenge interface | `a22da037d2e4fc737bb5b88ae3ae3dee02376a329dd36f1b918bbf1c010905df` |
| `MSJS_Verified_Core_ver4.lean` | Core proofs accepted in Lean Comparator Live | `093483c0a017a1ded6e683d52e055cdf6e7ea1cb5dbece67e2a6a0da07996016` |
| `MSJS_Grand_Unified_Formalization_Parts1_92_ver4.lean` | Extended 92-part source (corrected; under audit) | `e8a6b29f89e6a7b1c019a4ec4a11cc13a5860434d5e78831ac766c70e0d3c068` |
| `MSJS_Technical_Note_Lean4_Parts1_92_ver4_EN.pdf` | English technical note | — |
| `MSJS_Technical_Note_Lean4_Parts1_92_ver4_AR.pdf` | Arabic technical note | — |

## Citation

```bibtex
@software{soubeh_2026_msjs_lean4_v4,
  author    = {Suobeh, Mahmoud Sabri Jaber},
  title     = {{Lean 4 Formalization, Conditional Modular Reduction, and Boundary Analysis of the MSJS Framework for the Collatz Conjecture (Parts 1--92, v4)}},
  month     = dec,
  year      = {2026},
  publisher = {Zenodo},
  version   = {v4},
  doi       = {10.5281/zenodo.25430360},
  url       = {https://doi.org/10.5281/zenodo.25430360}
}
```
