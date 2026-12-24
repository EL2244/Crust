import Ml87.Glaze.Game.Statement.Continuous
-- A copy of `Glaze.Game.Statement.Decision` at the constants of ML-DSA-87, with a wider control and the converse of the link.
/-! # Glaze: grid MLWE and continuous errors as decision problems

`GridLink` bounds the chance that a test accepts real samples, which is what a forgery game needs. `Link` bounds the advantage of each test, as Lemma E4 of
proofs/rime-variants.md prints it, for the same reduction. `Back` is its converse, so through this reduction the two advantages bound each other above `2⁻⁹⁹`. These two
claims say nothing of advantages up to `2⁻⁹⁹`, while the bounds are read from `2⁻¹⁹²` on. In that range `GridLink` and its converse `BackRatio` serve the tests that rarely accept a uniform vector.
Two more claims pass through the reduction at the widths of the rows. A test that does not read the vector gains nothing, and a test with no bound on its work wins, so the advantage is no
constant among the tests of grid MLWE. The winning test is not of the form that the bounds use, which runs a forger. -/
noncomputable section
namespace Glaze.Game.Decision
open Common hiding Vec
open JointTest

/-- **Lemma E4.** The link costs a factor and the term `2⁻⁹⁹`. -/
def Link : Prop := ∀ (σ : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 8 Fq)), 2⁻¹ ≤ σ.1 → 2⁻¹ ≤ σ.2 →
  |gridMlwe σ D| ≤ (1 + 2⁻¹ ^ 14) * |continuousMlwe (narrower σ) rounding (normalForm D)| + 2⁻¹ ^ 99
/-- **The converse.** The advantage of the reduction at continuous errors is at most that of the test on the grid, plus `2⁻⁹⁹`. -/
def Back : Prop := ∀ (σ : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 8 Fq)), 2⁻¹ ≤ σ.1 → 2⁻¹ ≤ σ.2 →
  |continuousMlwe (narrower σ) rounding (normalForm D)| ≤ |gridMlwe σ D| + 2⁻¹ ^ 99
/-- **The converse with no added term.** Let `y` bound the chance that the test accepts a uniform vector, as in `GridLink`. Then the converse costs `2⁻⁹⁵` times the sum of the advantage and `y`. -/
def BackRatio : Prop := ∀ (σ : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 8 Fq)) (y : ℝ), 2⁻¹ ≤ σ.1 → 2⁻¹ ≤ σ.2 →
  Pr (do let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid σ); D x.1 a (← sample (Common.unif _))) ≤ y →
  |continuousMlwe (narrower σ) rounding (normalForm D)| ≤ |gridMlwe σ D| + 2⁻¹ ^ 95 * (|gridMlwe σ D| + y)
/-- **A test on the matrix, the seed and the rounded fractions gains nothing**, at all widths. -/
def Blind : Prop := ∀ (σ : ℝ × ℝ) (G : Pair → Rho × Mat → P Prop),
  continuousMlwe (narrower σ) rounding (normalForm fun r a _ => G r a) = 0
/-- A pair with entries from -128 to 127. -/
def boxed (s : (Fin (7 * 256) → Fin 256) × (Fin (8 * 256) → Fin 256)) : Pair := (fun i => (s.1 i : ℤ) - 128, fun i => (s.2 i : ℤ) - 128)
/-- The test whether the vector is the image of such a pair. -/
def short : Pair → Rho × Mat → Common.Vec 8 Fq → P Prop := fun _ a t => pure (∃ s, image a.2 (boxed s) = t)
/-- **Control.** At deviations from 1/2 to 7.3 this test wins, and so it wins at the deviations 0.9995 and 0.6622 of the rows. -/
def Won : Prop := (∀ σ : ℝ × ℝ, 2⁻¹ ≤ σ.1 → σ.1 ≤ 7.3 → 2⁻¹ ≤ σ.2 → σ.2 ≤ 7.3 → 0.9 ≤ |continuousMlwe (narrower σ) rounding (normalForm short)|) ∧
  ∀ ρ : Row, 0.9 ≤ |continuousMlwe (narrower (ρ.grid.1, ρ.grid.2)) rounding (normalForm short)|

end Glaze.Game.Decision
