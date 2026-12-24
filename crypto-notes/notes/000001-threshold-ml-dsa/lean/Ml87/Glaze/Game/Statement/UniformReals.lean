import Ml87.Glaze.Game.Statement.Continuous
-- A copy of `Glaze.Game.Statement.UniformReals` at the constants of ML-DSA-87.
/-! # Glaze: MLWE with continuous errors beside the form with uniform reals

`continuousMlwe` tells `A x + e` from `u + e`. Definition 4.6 of ePrint 2012/090 has uniform reals modulo `q` on the other side (`againstReals`). A real sample is an
integer plus its error, so its fraction is that of the error. The two advantages differ by at most the distance between these fractions and uniform
ones. It is negligible once the errors pass the smoothing parameter of the integers. It is about `2^-7.8` with 2,048 coefficients at the deviation 0.661, and
`2^-23.3` with 3,840 at 0.999 (computed by code/calc/variants/glaze_87_lean_figures.py, in first order in the smoothing error). A test on all fractions gains it
against uniform reals, so that form can give no bound below these figures on these rows. -/
noncomputable section
namespace Glaze.Game.UniformReals
open Common hiding Vec
open Common.Gauss JointTest MeasureTheory ProbabilityTheory Real

/-- Independent uniform reals in `[0, q)`. -/
def evenly (n : ℕ) : Measure (Common.Vec n ℝ) := .pi fun _ => volume[|Set.Ico 0 q]
/-- **The form with uniform reals.** Tell `A x + e` from uniform reals modulo `q`. -/
def againstReals {V : Type} [Inhabited V] (s : ℝ × ℝ) (read : RealPair → PMF V) (D : Square × Mat → V → P Prop) : ℝ :=
  Pr (do
    let a ← sample (Common.unif (Square × Mat)); let x ← sample (Common.unif (Common.Vec 7 Fq))
    D a (← sample (blurred s read (a.1.app x, a.2.app x)))) -
  Pr (do let a ← sample (Common.unif (Square × Mat)); D a (← sample (mix ((evenly 7).prod (evenly 8)) read)))

/-- **The two advantages are near.** `delta s` is the smoothing error of the integers at the deviation `s`. On the rows the gap is under `2^-6.9`, and under `2^-22.4` on the wider key. -/
def Near : Prop := (∀ n, IsProbabilityMeasure (evenly n)) ∧
  ∀ (V : Type) [Inhabited V] [Countable V] (read : RealPair → PMF V) D, (∀ v, Measurable (read · v)) →
    (∀ s : ℝ × ℝ, 0 < s.1 → 0 < s.2 → |continuousMlwe s read D - againstReals s read D| ≤
      √((1 + delta s.1 ^ 2) ^ 1792 * (1 + delta s.2 ^ 2) ^ 2048 - 1) / 2) ∧
    ∀ ρ ∈ rows, ρ.T < ρ.N → let s := narrower (ρ.grid.1, ρ.grid.2)
      |continuousMlwe s read D - againstReals s read D| ≤ if ρ.width.2 = 1 then 1.5 / 2 ^ 23 else 1.04 / 2 ^ 7

/-- A coin with the chance `(1 + cos 2πy)/2`, for one real `y` of one sample. -/
def wave (y : RealPair) : PMF Bool := biased (.ofReal ((1 + cos (2 * π * y.2 0)) / 2))
/-- **The floor against uniform reals.** The coin reads no matrix and makes no call. On the rows it gains at least `2⁻¹⁴` from one coefficient (`2⁻³⁰` on the wider key), and it gains
nothing where both sides have errors. -/
def Floor : Prop := let D : Square × Mat → Bool → P Prop := fun _ b => pure (b = true)
  (∀ s, againstReals s wave D = exp (-(2 * π ^ 2 * s.2 ^ 2)) / 2 ∧ continuousMlwe s wave D = 0) ∧
  ∀ ρ ∈ rows, ρ.T < ρ.N → 2⁻¹ ^ (if ρ.width.2 = 1 then 30 else 14) ≤ againstReals (narrower (ρ.grid.1, ρ.grid.2)) wave D
/-- The integer parts. -/
def floors (y : RealPair) : PMF (Common.Vec 7 Fq × Common.Vec 8 Fq) := pure (modq fun i => ⌊y.1 i⌋, modq fun i => ⌊y.2 i⌋)
/-- **Control.** With no errors, the test whether the samples are an image wins. `Decision.Won` is a control at the widths of the rows. -/
def Solved : Prop := 1 - 2⁻¹ ^ 1000 ≤ continuousMlwe (0, 0) floors fun a b => pure (∃ x, (a.1.app x, a.2.app x) = b)

end Glaze.Game.UniformReals
