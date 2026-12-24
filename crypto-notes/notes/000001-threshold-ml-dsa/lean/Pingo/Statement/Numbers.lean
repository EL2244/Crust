import Pingo.Statement.Claim

/-! # Pingo: the bound in numbers

The bound of `Unforgeable` lies between the larger and the sum of two parts (`TwoParts`). One part reads no advantage (`free`), and
the other carries the sum of the two advantages (`carried`). The claims give both in numbers on each of the sixteen rows, at the order
`α` that is listed for the row, `α' = 12,000` and a pick loop of `2¹⁸` rounds.

**Premises.** The caps on the counts, and the computed sizes of `Z` and `t` (`Within`).

**Departures.** Draws are exact and the key comes from a dealer, so the prices of samplers and of key generation are absent. The
caps are not those of `proofs/pingo.md`. The count `q` holds the adversary's own calls of oracles, up to `2¹²⁸`, where `Q_h` there holds all
calls, up to `2¹⁸⁰`. That file counts runs of step 1 (up to `2⁶⁴`), pools at step 3 (up to `2⁶²`) and attempts at step 4. Here `n` counts
the commands that start a pool and also prices the masks of `κ`, and attempts count at step 2, also if the pool is dropped there.
A start, a proof or an answer counts once for each signer that is asked: `OnLine` allows `2⁶²` pools and `2⁶⁴` blocks with `T - f` honest
signers each, which is `3 · 2⁶²` starts on eight rows, and `Wide` the same with `T` signers. At the wide caps the loss is 0.688 bit, above the 0.59 of that
file, since one piece of each mask is kept.

**Reading.** The part with no advantage, near `2⁻⁹¹`, is larger than `2⁻¹⁹²`, so a loss shows in the sum only above that part. The
advantages are those of solvers that make more calls than the forger (`ReductionCalls`, `JointTest.ForgerCalls`), and the figures do
not price this. At the caps a solver adds up to `2^{96.1}` calls, beside its reads of known bits and the trials of its loop, so an assumption that is read
per unit of work gives a `y` far above `2⁻¹⁹²`: `2⁻⁹²` to `2⁻⁸⁰` by row with the loop, and `2⁻⁶⁴` at `2¹²⁸` calls.
The sizes of `Z` and `t` in `Within` are premises. `KeyOnlyInNumbers` serves each dealer for which key-only forgery is
bounded. The keys of `proofs/pingo.md` on small families are not modelled. -/
noncomputable section
namespace Pingo
open Real
open Common Common.Threshold Coin
open Bound (Printed lines)

namespace Budget
variable (N : Budget)

/-- The part of the bound that reads no advantage. -/
def free (ρ : Row) (Z t α α' : ℝ) (L : ℕ) : ℝ :=
  let n := Scores.figures ρ Z α' t
  N.small + exp (N.masks ρ α) *
    (1 / 2 ^ 219 + JointTest.freshTerm n ⟨N.a, N.r, L⟩ N.calls N.acts + N.a * n.k ^ n.h * t) ^ (1 - 1 / α)
/-- The part that carries the sum `y` of the two advantages. -/
def carried (ρ : Row) (R Z t α α' : ℝ) (L : ℕ) (y : ℝ) : ℝ :=
  let n := Scores.figures ρ Z α' t
  exp (N.masks ρ α) * ((Z * n.k ^ n.h) ^ N.a * n.M ^ (N.r / α') * (JointTest.loopFactor n L ^ N.a * R *
    (y + (N.calls + 2 ^ 8 * (L + 2) * N.acts + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / α')) ^ (1 - 1 / α)

/-- The caps on a line `x`, where a pool and an answer count `h` times and a proof `p` times. The mass of the lack is at most the
computed figure of the row plus the half unit of its rounding. -/
structure Within (x : Row × Printed) (h p : ℕ) (Z t : ℝ) : Prop where
  q : N.q ≤ 2 ^ 128
  m : N.m ≤ 2 ^ 80
  w : N.w ≤ 2 ^ 77
  a : N.a ≤ 2 ^ 72
  n : N.n ≤ h * 2 ^ 62
  s : N.s ≤ p * 2 ^ 64
  r : N.r ≤ h * 2 ^ 64
  lack : 1 ≤ Z ∧ N.a * (Z - 1) ≤ (x.2.lack3 + 0.5) / 1000
  tail : 0 ≤ t ∧ t ≤ 1 / 2 ^ 350 + x.1.f * 2 ^ (-169.9 : ℝ)
/-- The caps with `T - f` honest signers for each pool and block. -/
abbrev OnLine (x : Row × Printed) := N.Within x (x.1.T - x.1.f) (min x.1.active (x.1.T - x.1.f))
/-- The caps with all signers honest. -/
abbrev Wide (x : Row × Printed) := N.Within x x.1.T x.1.active

/-- The bound and its two parts at the orders of a line. -/
abbrev boundAt (x : Row × Printed) (R Z t y : ℝ) : ℝ := N.bound x.1 R Z t x.2.order 12000 (2 ^ 18) y
abbrev freeAt (x : Row × Printed) (Z t : ℝ) : ℝ := N.free x.1 Z t x.2.order 12000 (2 ^ 18)
abbrev carriedAt (x : Row × Printed) (R Z t y : ℝ) : ℝ := N.carried x.1 R Z t x.2.order 12000 (2 ^ 18) y
end Budget

/-- The loss on each row at `2⁻¹⁹²`, in thousandths of a bit and rounded up. -/
def losses : List ℕ := [507, 337, 342, 387, 453, 400, 524, 409, 518, 558, 479, 503, 470, 455, 465, 588]

/-- **The bound lies between the larger of its two parts and their sum.** -/
def TwoParts : Prop := ∀ (N : Budget) (ρ : Row) (R Z t α α' : ℝ) (L : ℕ) (y : ℝ), 0 ≤ R → 0 ≤ Z → 0 ≤ t → 1 < α → 0 ≤ y →
  N.free ρ Z t α α' L ≤ N.bound ρ R Z t α α' L y ∧ N.carried ρ R Z t α α' L y ≤ N.bound ρ R Z t α α' L y ∧
  N.bound ρ R Z t α α' L y ≤ N.free ρ Z t α α' L + N.carried ρ R Z t α α' L y

/-- **The part with no advantage** is at most `2^{-91.6}` on each row. -/
def FreePart : Prop := ∀ x ∈ lines, ∀ (N : Budget) (Z t : ℝ), N.OnLine x Z t → N.freeAt x Z t ≤ 2 ^ (-91.6 : ℝ)

/-- **The loss on each row.** If the advantages sum to `y ≥ 2⁻¹⁹²`, the other part is at most `R y` times two to the loss of the row.
Each loss is at most 0.588 bit, and at most the figure that `code/calc/variants/pingo_terms.out` prints for the row. -/
def RowLoss : Prop := losses.length = lines.length ∧ ∀ z ∈ lines.zip losses, z.2 ≤ 588 ∧ z.2 ≤ 10 * z.1.2.lost2 ∧
  ∀ (N : Budget) (R Z t y : ℝ), N.OnLine z.1 Z t → 1 ≤ R → 1 / 2 ^ 192 ≤ y →
    N.carriedAt z.1 R Z t y ≤ 2 ^ (z.2 / 1000 : ℝ) * R * y

/-- **The whole bound**, on each row, for advantages that sum to `y ≥ 2⁻¹⁹²`. The orders lie in the range of `Unforgeable`. -/
def WholeBound : Prop := ∀ x ∈ lines, (2 ≤ x.2.order ∧ x.2.order ≤ 2 ^ 12) ∧
  ∀ (N : Budget) (R Z t y : ℝ), N.OnLine x Z t → 1 ≤ R → 1 / 2 ^ 192 ≤ y →
    N.boundAt x R Z t y ≤ 2 ^ (-91.6 : ℝ) + 2 ^ (0.588 : ℝ) * R * y

/-- **The whole bound with no advantage.** -/
def NoAdvantage : Prop := ∀ x ∈ lines, ∀ (N : Budget) (R Z t : ℝ), N.OnLine x Z t → 1 ≤ R →
  N.boundAt x R Z t 0 ≤ 2 ^ (-91.6 : ℝ) + R * 2 ^ (-256.3 : ℝ)

/-- **The wide caps.** The part with no advantage is at most `2^{-90.8}`, and the loss is at most 0.688 bit. -/
def WideBound : Prop := ∀ x ∈ lines, ∀ (N : Budget) (R Z t : ℝ), N.Wide x Z t → 1 ≤ R →
  N.freeAt x Z t ≤ 2 ^ (-90.8 : ℝ) ∧ (∀ y, 1 / 2 ^ 192 ≤ y → N.carriedAt x R Z t y ≤ 2 ^ (0.688 : ℝ) * R * y) ∧
  N.boundAt x R Z t 0 ≤ 2 ^ (-90.8 : ℝ) + R * 2 ^ (-256.2 : ℝ)

/-- **Forgery in numbers.** In the setting of `Unforgeable`, let `y` be the sum of the two advantages, or `2⁻¹⁹²` if that is more. -/
def ForgeryInNumbers : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (x : Printed), (Γ.row, x) ∈ lines → Γ.Proper C h (given deal pass) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C h some A N (2 ^ 18); let seen := deal.map fun d => (h.seen d.1, d.2)
  let y := max (JointTest.decides seen (JointTest.accepting B) + World.rom.stmsis65 (JointTest.solving (seen.map (·.1)) B)) (1 / 2 ^ 192)
  (N.OnLine (Γ.row, x) Z t → forgery Γ C A ≤ 2 ^ (-91.6 : ℝ) + 2 ^ (0.588 : ℝ) * R * y) ∧
  (N.Wide (Γ.row, x) Z t → forgery Γ C A ≤ 2 ^ (-90.8 : ℝ) + 2 ^ (0.688 : ℝ) * R * y)
/-- **The same at any bound `y` on key-only forgery**, from `2⁻¹⁹²` on. -/
def KeyOnlyInNumbers : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (x : Printed), (Γ.row, x) ∈ lines → Γ.Proper C h (given deal pass) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ y, JointTest.keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some A N (2 ^ 18)) ≤ y → 1 / 2 ^ 192 ≤ y →
  (N.OnLine (Γ.row, x) Z t → forgery Γ C A ≤ 2 ^ (-91.6 : ℝ) + 2 ^ (0.588 : ℝ) * R * y) ∧
  (N.Wide (Γ.row, x) Z t → forgery Γ C A ≤ 2 ^ (-90.8 : ℝ) + 2 ^ (0.688 : ℝ) * R * y)
end Pingo
