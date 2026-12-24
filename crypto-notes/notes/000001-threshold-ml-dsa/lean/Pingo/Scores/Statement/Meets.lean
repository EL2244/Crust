import Pingo.Scores.Statement.Cheaters
import Pingo.Statement.Exact

/-! # Pingo meets the premises of the game on attempts

The game on attempts of `JointTest` asks for bounds on the masses of one attempt. `Meets` says that Pingo with exact draws
has them, given two bounds on the strings under the label twist: the mean mass of the lack (`Lacks`) and the chance of a total
beyond 7.3 nats (`Tails`). `FromRotations` derives these two from the lemma on computed rotations, which is a premise (`Rotations`).

**Departures.** The radius has a floor at 8, which adds the factor `1 + 2⁻¹¹⁰` for each signer. The extreme totals are the largest and
the least score that the equations allow, so they read the strings alone. The exception of the lemma on rotations then adds
`2⁻¹¹⁸` to `Z` and `f 2^(-169.9)` to the tail, where `proofs/pingo.md` pays the second term in an earlier game.

**Limits.** `Good` asks the key check for every set of `T'` parties. The keys for small families serve listed sets only, so for these
keys `Good` fails or the handed values fix the key, and the claim has no content for them. The tilted draw is one step of the simulator,
and its cost is not stated here. No claim here gives a size of `Z` or of the tail. Strings that are all void meet `Rotations` too, and
then nobody signs. For the printed strings `RareVoid` bounds the chance of a void rotation. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical JointTest Pingo.Coin Pingo.Relation
open Common
open scoped ENNReal
variable (Γ : Family) (C : Finset (Party Γ))

/-- The deal fits what the proof hands out, each part passes the key check, and the matrix has even cosets. -/
def Good (h : Handed Γ) (d : Dealt Γ) (k : KeyOnly.Key) : Prop :=
  h.Fits C d k.2 ∧ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 k.1.2

/-- For entries and a challenge that are fixed before the strings, the lack has a mean mass of at most `Z - 1`. -/
def Lacks (Z : ℝ) : Prop := ∀ (A : Team Γ) e c, Fit c →
  mean (unif (Party Γ → Γ.tw.W)) (fun ω => ∑' v, lackAt C A e ω c v) ≤ .ofReal (Z - 1)

/-- With an independent honest total, the chance is at most `t` that each cheater can prove some score and `n_H + m⁺` or `n_H + m⁻` passes 7.3 nats in size. -/
def Tails (t : ℝ) : Prop := ∀ (A : Team Γ) e c, Fit c →
  mean (unif (Party Γ → Γ.tw.W)) (fun ω => mean (honest C A) fun n => ind (Open C A e ω c ∧
    ¬ ((|n + top C A e ω c| : ℤ) * delta ≤ 7.3 ∧ (|n + bottom C A e ω c| : ℤ) * delta ≤ 7.3))) ≤ .ofReal t

/-- The figures: `T'` signers at most, the factor `e_c (1 + 2⁻¹¹⁰) e_s` for each, and the moment `e^{0.51 α² ε²}` of a release. -/
def figures (r : Row) (Z α t : ℝ) : JointTest.Figures :=
  ⟨r.active, cutFactor * (1 + 2⁻¹ ^ 110) * smoothFactor (1 / 2 ^ 110), Z, α, Real.exp (0.51 * α ^ 2 * eps ^ 2), t, 1 / 2 ^ 110⟩

/-- **Pingo with exact draws meets the premises of the game on attempts**, on each row, for at most `f` corrupt parties and each
order from 2 to `2²⁸`. -/
def Meets : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (Z α t : ℝ),
  Γ.row ∈ rows → Γ.draws = exact Γ.row Γ.tw → #C ≤ Γ.row.f → 1 ≤ Z → 2 ≤ α → α ≤ 2 ^ 28 → 0 ≤ t → Lacks Γ C Z → Tails Γ C t →
  (test Γ C h some).Meets (Good Γ C h) (figures Γ.row Z α t)

/-- All sets of strings are measurable. -/
instance (tw : Twists) : MeasurableSpace tw.W := ⊤

/-- The lemma on computed rotations, as a premise on the strings. A rotation that is not void has its integer matrix near its
exact rotation. Further, a uniform string has a joint distribution `p` with hidden reals `t` that give a rotation `rot t`. The reals
and the shift of the string have at most `k` times the distribution of an exact rotation (`Exact`) and an independent uniform shift, and
the rotation of the string is void or its integer matrix is near `rot t`, except with chance `x`. -/
structure Rotations (tw : Twists) (k x : ℝ) : Prop where
  own : ∀ w, ¬ tw.void w → Near near (tw.matrix w) (tw.turn w)
  behind : ∃ (T : Type) (_ : MeasurableSpace T) (τ : Measure T) (rot : T → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (p : Measure (T × tw.W)),
    Exact T τ rot ∧ IsProbabilityMeasure p ∧ p.map Prod.snd = (unif tw.W).toMeasure ∧
    p.map (Prod.map id tw.shift) ≤ ENNReal.ofReal k • τ.prod shift.toMeasure ∧
    p {y | ¬ tw.void y.2 ∧ ¬ Near near (tw.matrix y.2) (rot y.1)} ≤ .ofReal x

/-- **The two bounds on the strings, from the lemma on rotations** at its figures `1 + 2^(-21.5)` and `2^(-169.9)`. -/
def FromRotations : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)), Γ.row ∈ rows → #C ≤ Γ.row.f →
  Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  Lacks Γ C (rowZ Γ.row + 2⁻¹ ^ 118) ∧ Tails Γ C (rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ))

end Pingo.Scores
