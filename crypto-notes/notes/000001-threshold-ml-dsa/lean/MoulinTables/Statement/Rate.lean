import MoulinTables.Statement.Honest

/-! # Frazil in three rounds: how often one attempt passes

In the random oracle model, the run of `Honest` follows key generation on a uniform matrix, with a stock of one attempt. The corrupt parties draw their noise
by the steps. The attempt passes the verdict, and Verify accepts the signature *but for the count of hints*, with a chance of at least 0.53 times the
shares of keys that pass the key test and of challenges that are admitted. So the noise is neither too wide for the bound on `z` nor for the hints to
repair `w₁`.

**Not claimed:** that at most 55 hints are set. This rests on the ranking of offsets: programs give it a chance of 0.96 to 0.98, and a rough sum gives about
a third with no ranking. The bound is a mean over
keys. It counts the challenge of rank 0 alone, where Pick tries 16. Programs give the two shares as 0.99 and 0.69. The noise is exact, and no rate under the
chains of `Sampled` is claimed. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Classical
open MoulinCores (bits)
variable {p : Profile}

/-- The sum of the noises of the corrupt parties on attempt 0. Their points read no secret. -/
def followers (C : Finset p.Party) (s : Split p) : PMF Pair := (∑ j, · j) <$> each p.N fun j => if j ∈ C then s.noise 0 0 j else pure 0
/-- The points of a sharing among all members of each panel, in which those of `C` read no secret, with no move of a centre. -/
def Split.Shared (s : Split p) (C : Finset p.Party) : Prop := (∀ j ∈ C, s.unit₁ j = 0 ∧ s.unit₂ j = 0) ∧
  (∀ i, ∑ j ∈ p.wide 0 i, s.base₁ j i = 0) ∧ (∀ i, ∑ j ∈ p.narrow 0 i, s.base₂ j i = 0) ∧ s.move₁ = 0 ∧ s.move₂ = 0
/-- Caps on the noise of a whole panel and on the error of `r` digits. The least widths meet them at panels of 12 and 17 beside 8, and of 2 and 3 beside 1,
from 11 digits on. -/
def Profile.Priced (p : Profile) (r : ℕ) : Prop := p.T₁ * p.dev.1 ^ 2 ≤ 94000 ^ 2 ∧ p.T₂ * p.dev.2 ^ 2 ≤ 10500 ^ 2 ∧ digitError r p.T₂ ≤ 36000
/-- The run from key generation on: the first list passes, and Verify accepts its signature with any number of hints. The messages may read the whole
public key. -/
def passes (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key); let y ← sample (followers C (v.points 0))
  let r ← (around C C' Q (coordinate C { v with help := fun _ => y } (msg key.pub) (msg' key.pub))).serve (keeper key) {}
  match r.1.1.first with | some o => verify call key.pub.pk (msg key.pub) o.made | none => pure False
def keyShare : ℝ := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
def challengeShare : ℝ := (ballLaw.toOuterMeasure {c | Admitted c}).toReal

/-- **The rate, but for the count of hints.** The premises are those of `Runs` beside the key test, together with a stock of one attempt, the caps of `Priced`
and points that meet `Shared`. -/
def Rate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes),
  (∀ key, KeyTest key.2 → Runs C Q v key) → v.stock = 1 → p.Priced v.digits → (v.points 0).Shared C →
  0.53 * keyShare * challengeShare - bits 20 ≤ Pr (passes C C' Q v msg msg')

end MoulinTables
