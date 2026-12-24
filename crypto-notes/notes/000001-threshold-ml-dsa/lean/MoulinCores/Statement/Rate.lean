import MoulinCores.Statement.Honest
import MoulinCores.Statement.Test

/-! # Serac: how often one honest attempt signs

In the random oracle model, the honest run of `Honest` follows key generation on a uniform matrix. At two rows of proofs/serac.md it signs with
a chance of at least 0.16 and 0.10, times the shares of keys that pass the key test and of challenges that are admitted. Programs
give these shares as 0.99 and 0.985, and the model behind Table 1 of `proofs/serac.md` signs in 0.27 and 0.26 of its attempts
(`code/calc/variants/moulin_cores_costs.py`). The bound is coarser, since it counts hints
and long responses by Chernoff's bounds. With these shares it gives 6.4 and 10.3 attempts for a signature, where section 6 of proofs/serac.md has 3.6 to 3.9.

The claim is for one attempt on new blocks, a new nonce and a new kit, with a dither of one part and exact noise. `Beside` has the same rate under
the chains. It is a mean over keys and bounds no single key: it would hold if five keys in six never signed. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Classical
variable {p : Profile}

/-- The honest run from key generation on gives a signature. The message may read the whole public key. -/
def signs (N : Counts) (v : Choices p) (msg : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← (around ∅ N (coordinate v (msg key.pub))).serve (keeper key) {}
  pure (r.1.1 ≠ none)
/-- The share of stock keys that pass the key test. -/
def keyShare : ℝ := (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal
/-- The share of answers of the hash whose challenge is admitted. -/
def challengeShare : ℝ := (ballLaw.toOuterMeasure {c | Admitted c}).toReal
/-- Cells of 11 bits whose rounded sum `J` is sent back in 10 bits, deviations at most 0.01% and 1.1% above the least ones, as those of the chains at both rows, and a cut
that loses at most 512 points at each place. -/
def Profile.Priced (p : Profile) : Prop := p.r = 11 ∧ p.r₂ = 10 ∧
  (p.dev.1 ≤ 1.0001 * (deviation p.k p.sure).1 ∧ p.dev.2 ≤ 1.011 * (deviation p.k p.sure).2) ∧ ∀ i, p.below i + p.above i ≤ 512

/-- **The rate.** The run has room for one attempt and one test, and the points are those of a sharing among the signers. -/
def Rate : Prop := ∀ (p : Profile) (N : Counts) (v : Choices p) (msg : Public → Bytes), p.Ok → p.Priced → 1 ≤ N.tries → 1 ≤ N.tests →
  ∑ j ∈ p.signers v.crew, v.points.unit j = 1 → ∑ j ∈ p.signers v.crew, v.points.base j = 0 →
  (p.T = 17 ∧ p.f = 8 ∧ p.k = 480 → 0.16 * keyShare * challengeShare - bits 20 ≤ Pr (signs N v msg)) ∧
  (p.T = 13 ∧ p.f = 12 ∧ p.k = 320 → 0.1 * keyShare * challengeShare - bits 20 ≤ Pr (signs N v msg))

end MoulinCores
