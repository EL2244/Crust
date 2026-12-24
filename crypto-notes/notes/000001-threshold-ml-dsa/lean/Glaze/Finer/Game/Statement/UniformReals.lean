import Glaze.Finer.Game.Statement.Continuous
-- A copy of `Glaze.Game.Statement.UniformReals` for cells of 11 bits and more signers.
/-! # Glaze: MLWE with continuous errors beside the form with uniform reals

`continuousMlwe` tells `A x + e` from `u + e`. Definition 4.6 of ePrint 2012/090 has uniform reals modulo `q` on the other side (`againstReals`). A real sample is an
integer plus its error, so its fraction is that of the error. The two advantages differ by at most the distance between these fractions and uniform
ones. It is negligible once the errors pass the smoothing parameter of the integers. At the deviation 1.4666 and 1,536 coefficients it is about
`2^-56.8` (computed), and a test on all fractions gains it against uniform reals. So that form can give no bound below this figure at these widths. -/
noncomputable section
namespace Glaze.Game.UniformReals
open Common hiding Vec
open Common.Gauss JointTest MeasureTheory ProbabilityTheory Real

/-- Independent uniform reals in `[0, q)`. -/
def evenly (n : ℕ) : Measure (Common.Vec n ℝ) := .pi fun _ => volume[|Set.Ico 0 q]
/-- **The form with uniform reals.** Tell `A x + e` from uniform reals modulo `q`. -/
def againstReals {V : Type} [Inhabited V] (s : ℝ × ℝ) (read : RealPair → PMF V) (D : Square × Mat → V → P Prop) : ℝ :=
  Pr (do
    let a ← sample (Common.unif (Square × Mat)); let x ← sample (Common.unif (Common.Vec 5 Fq))
    D a (← sample (blurred s read (a.1.app x, a.2.app x)))) -
  Pr (do let a ← sample (Common.unif (Square × Mat)); D a (← sample (mix ((evenly 5).prod (evenly 6)) read)))

/-- **The two advantages are near.** `delta s` is the smoothing error of the integers at the deviation `s`. On the rows the gap is under `2^-55.7`. -/
def Near : Prop := (∀ n, IsProbabilityMeasure (evenly n)) ∧
  ∀ (V : Type) [Inhabited V] [Countable V] (read : RealPair → PMF V) D, (∀ v, Measurable (read · v)) →
    (∀ s : ℝ × ℝ, 0 < s.1 → 0 < s.2 → |continuousMlwe s read D - againstReals s read D| ≤
      √((1 + delta s.1 ^ 2) ^ 1280 * (1 + delta s.2 ^ 2) ^ 1536 - 1) / 2) ∧
    ∀ ρ ∈ rows, ρ.T < ρ.N → let s := narrower (ρ.grid.1, ρ.grid.2)
      |continuousMlwe s read D - againstReals s read D| ≤ 1.23 / 2 ^ 56

/-- A coin with the chance `(1 + cos 2πy)/2`, for one real `y` of one sample. -/
def wave (y : RealPair) : PMF Bool := biased (.ofReal ((1 + cos (2 * π * y.2 0)) / 2))
/-- **The floor against uniform reals.** The coin reads no matrix and makes no call. On the rows it gains at least `2⁻⁶³` from one coefficient, and it gains
nothing where both sides have errors. -/
def Floor : Prop := let D : Square × Mat → Bool → P Prop := fun _ b => pure (b = true)
  (∀ s, againstReals s wave D = exp (-(2 * π ^ 2 * s.2 ^ 2)) / 2 ∧ continuousMlwe s wave D = 0) ∧
  ∀ ρ ∈ rows, ρ.T < ρ.N → 2⁻¹ ^ 63 ≤ againstReals (narrower (ρ.grid.1, ρ.grid.2)) wave D
/-- The integer parts. -/
def floors (y : RealPair) : PMF (Common.Vec 5 Fq × Common.Vec 6 Fq) := pure (modq fun i => ⌊y.1 i⌋, modq fun i => ⌊y.2 i⌋)
/-- **Control.** With no errors, the test whether the samples are an image wins. `Decision.Won` is a control at the widths of the rows. -/
def Solved : Prop := 1 - 2⁻¹ ^ 1000 ≤ continuousMlwe (0, 0) floors fun a b => pure (∃ x, (a.1.app x, a.2.app x) = b)

end Glaze.Game.UniformReals
