import Glaze.SetCounts.Statement.Counts
import Glaze.SetCounts.Statement.KeyControls
import Glaze.SetCounts.Statement.Rules
/-! # Glaze with a count for each signer set: the lemmas that are new

proofs/glaze-set-counts.md. **Theorem 6 is not stated here, and no claim bounds forgery.** No file holds a game of parties for this form. These parts are
stated. The numbers of lemmas and tables are those of that proof.

| File | Text | What it holds |
|-|-|-|
| `Key` | section 1, Lemma 1 on rests, shares and `σ*` | a dealt key with exact draws, for each number of polynomials |
| `Counts` | Lemma 2, the numbers `N_t` | matrices with letters |
| `Rules` | Lemma 3, and the order of Release, Close and Open | steps of honest members with no messages, under the rules that Lemmas 4 (b) and 7 of proofs/glaze.md give |
| `Slots` | Lemma 1 on a release, Lemma 4 | a player against two hosts that serve what Lemma 3 allows, for each additive map with even cosets |
| `Embed` | Lemma 5 | the step on errors for both formats, and the reduction on ML-DSA-65 |
| `Joined` | Lemmas 4 and 5 together | from the first half of Game 8 to MLWE with continuous errors, on ML-DSA-65 |
| `Rows` | Table 2, parts of Table 3 | (2′), variances under (1′) and ranges on all twelve rows, as arithmetic |
| `KeyControls` | | the rows meet the premises of `Key`, `Embed` and `Joined`, one run, and three controls |

**Further premises.** The claims on the key ask `2 ≤ h ≤ 5`, `z₀ ≤ 9` and `m ≤ 12`, which keep `e^Λ` under `1 + 2⁻¹⁴`, and a variance
over four squared steps for each copy. Lemma 5 asks `Π₀ > 0`, and Lemma 4 asks `η ≥ 1/2`. All rows meet these.

**In other folders.** `Ml87/Glaze/SetCounts` has `Embed`, `Joined` and the witnesses at the constants of ML-DSA-87. The charge of Lemma 3 (b) is in
`Glaze/Counted/Statement/Ledger` for both formats. `Glaze/Counted/Statement/Rules` has parts (a) to (d) in a game of the joined form on ML-DSA-65, where the
step on lanes reads proofs and not scores.

**Outside:**
* Adaptive corruption, quantum players, and a matrix from `ExpandA`. The set `U*` is fixed before the deal, and `A` is uniform.
* Theorem 6, its loss in bits, Games 1 to 7 of proofs/glaze.md, the step into the first half, heavy draws, the end at SelfTargetMSIS, key generation, and Tables A and B
  on births, names, locks and disks.
* A game of Glaze whose parties make the steps of `Rules`, and the player that turns these steps into the calls of `Slots`.
* A figure for the chance that a round of the pick loop stops, caps on loops, reals of finite precision, and samplers.
* (R1) to (R7) but for the ranges in `Rows`, the key check, and Tables 1 and 4. -/
