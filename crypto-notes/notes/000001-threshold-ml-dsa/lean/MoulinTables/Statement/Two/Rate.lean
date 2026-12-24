import MoulinTables.Statement.Two.Honest
import MoulinTables.Statement.Rate

/-! # Frazil in two rounds: how often one attempt passes

The model and the limits are those of three rounds (`Rate`): random oracles, a uniform matrix, a stock of one attempt, corrupt parties that draw their noise
by the steps, a mean over keys, and the challenge of rank 0 alone. **Not claimed:** that at most 55 hints are set, which
needs the ranking, and the counts of attempts that proofs/frazil.md prints. -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Classical
open MoulinCores (bits)
variable {p : Profile}

/-- The sum of the noises of the corrupt parties on attempt 0. Their points read no secret. -/
def followers (C : Finset p.Party) (s : Split p) : PMF Pair := (∑ j, · j) <$> each p.N fun j => if j ∈ C then s.noise 0 0 j else pure 0
/-- The points of a sharing among all members of each panel, in which those of `C` read no secret, with no move of a centre. -/
def Split.Shared (s : Split p) (C : Finset p.Party) : Prop := (∀ j ∈ C, s.unit₁ j = 0 ∧ s.unit₂ j = 0) ∧
  (∀ i, ∑ j ∈ p.wide 0 i, s.base₁ j i = 0) ∧ (∀ i, ∑ j ∈ p.narrow 0 i, s.base₂ j i = 0) ∧ s.move₁ = 0 ∧ s.move₂ = 0
/-- Caps on the variance of table and noise together, and on the error of `r` digits. The least widths meet them at panels of 12 and 17 beside 8 on row 2, and of
5 and 7 beside 3 on row 2s, from 11 digits on. All widths in bounds miss them at 5 of 5, 5 of 6, 5 of 7 and 17 of 17, which `Wide` covers. -/
def Profile.Priced (p : Profile) (r : ℕ) : Prop := p.row.step₁ ^ 2 * p.row.v₁ + p.T₁ * p.dev.1 ^ 2 ≤ 108300 ^ 2 ∧
  p.row.step₂ ^ 2 * p.row.v₂ + p.T₂ * p.dev.2 ^ 2 ≤ 18760 ^ 2 ∧ digitError r p.T₂ ≤ 36000
/-- The run from key generation on: the first list passes, and Verify accepts its signature with any number of hints. -/
def passes (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key); let y ← sample (followers C (v.points 0))
  let r ← (around C C' Q (coordinate C { v with help := fun _ => y } (msg key.pub) (msg' key.pub))).serve (keeper key) {}
  match r.1.1.first with | some o => verify call key.pub.pk (msg key.pub) o.made | none => pure False

/-- **The rate, but for the count of hints.** The premises are those of `Runs` beside the key test, together with a stock of one attempt, the caps of `Priced`
and points that meet `Shared`. The first factor is over 0.31 on all rows. -/
def Rate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes),
  (∀ key, KeyTest key.2 → Runs C Q v key) → v.stock = 1 → p.Priced v.digits → (v.points 0).Shared C →
  let r := 0.99 * Real.exp (-p.row.level - widest p.row p.seeds p.digit) - 0.023
  0.31 ≤ r ∧ r * keyShare * challengeShare - bits 20 ≤ Pr (passes C C' Q v msg msg')
/-- The caps of `Priced` with a larger first one. The least widths meet them at panels of 3 and 5 beside 2, and of 13 and 17 beside 8, on row 2s, from 11 digits on. -/
def Profile.Wide (p : Profile) (r : ℕ) : Prop := p.row.step₁ ^ 2 * p.row.v₁ + p.T₁ * p.dev.1 ^ 2 ≤ 116400 ^ 2 ∧
  p.row.step₂ ^ 2 * p.row.v₂ + p.T₂ * p.dev.2 ^ 2 ≤ 18760 ^ 2 ∧ digitError r p.T₂ ≤ 36000
/-- **The rate under the caps of `Wide`.** The first factor is over 0.22 on all rows. -/
def RateWide : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes),
  (∀ key, KeyTest key.2 → Runs C Q v key) → v.stock = 1 → p.Wide v.digits → (v.points 0).Shared C →
  let r := 0.99 * Real.exp (-p.row.level - widest p.row p.seeds p.digit) - 0.106
  0.22 ≤ r ∧ r * keyShare * challengeShare - bits 20 ≤ Pr (passes C C' Q v msg msg')

end MoulinTables.Two
