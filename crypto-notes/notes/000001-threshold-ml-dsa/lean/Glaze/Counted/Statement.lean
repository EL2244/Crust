import Glaze.Counted.Statement.Controls
import Glaze.Counted.Statement.Ripple
/-! # Glaze, joined and counted: the lemmas that are new in the join

proofs/glaze-counted.md. **Theorem B is not stated here, and no claim bounds forgery.** Its game needs the key on small groups modulo `p'` and the slots of
Lemma B5, and no file holds them for this form. These parts are stated.

| File | Text | What it holds |
|-|-|-|
| `Ledger` | (C2), Lemma B1 (b) | the integer charge against the value at each root, in both formats |
| `Rules` | (C1) to (C3), Lemmas B1 and B2 (a) | the rules over the steps of the joined form on the ideal check, under static corruption, on ML-DSA-65 |
| `Rows` | Tables 1 and 2, of Table 3 only `ω²`, `ε` and `Λ_r`, section 6 in part | the weights of the key, the budget (2′), `Q_e`, `Q_r` and ranges, on all fourteen rows |
| `Ripple` | Lemma B3, first claim | the moment of one release with letters and on the rows 171 to 178, and `Λ_r` on all rows |
| `Controls` | Table 4, in part | runs that meet the words of Lemma B1, and four rules dropped |

**Outside:**
* Theorem B, Corollary B1, the loss under 0.5 bit, Lemmas B4 and B5, Lemma B2 (b) beyond the count that it reads, Lemma 10, and the abort at `ℬ` (the second claim of Lemma B3).
* The rules below the ideal check: the real pool, proofs and their price `ε_P`, false lists, the step on lanes by seeds, restarts and disks. Tables A to C on keys, names and locks.
* On the rows of Table 2: the key check in integers and its soundness, Follow against the reals but for `b` on the rows 171 to 178, the length `K_b` against
  `Λ`, the floor, products under `0.11 P`, the caps of the engine, the
  wider steering of row 172, and any run to a release.
* The figures `Z`, `ε_f`, tails, samplers and `p_ℬ` of Table 3, (R5), the margin, the ratios of heavy draws, `η₁`, `η₂`, `n₀`, `Λ'_s` and `Λ_emb`. The rules and the ripple on ML-DSA-87. -/
