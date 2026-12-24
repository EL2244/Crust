import Glaze.Game.Statement.Continuous

/-! # Glaze: grid MLWE and continuous errors as decision problems

`GridLink` bounds the chance that a test accepts real samples, which is what a forgery game needs. `Link` bounds the advantage of each test, as Lemma E4 of
proofs/rime-variants.md prints it, for the same reduction. Two more claims pass through this reduction at the widths of the rows. A test that does not read the
vector gains nothing, and a test with no bound on its work wins, so the advantage in the bounds is no constant. -/
noncomputable section
namespace Glaze.Game.Decision
open Common hiding Vec
open JointTest

/-- **Lemma E4.** The link costs a factor and the term `2⁻⁹⁹`. -/
def Link : Prop := ∀ (σ : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 6 Fq)), 2⁻¹ ≤ σ.1 → 2⁻¹ ≤ σ.2 →
  |gridMlwe σ D| ≤ (1 + 2⁻¹ ^ 14) * |continuousMlwe (narrower σ) rounding (normalForm D)| + 2⁻¹ ^ 99
/-- **A test on the matrix, the seed and the rounded fractions gains nothing**, at all widths. -/
def Blind : Prop := ∀ (σ : ℝ × ℝ) (G : Pair → Rho × Mat → P Prop),
  continuousMlwe (narrower σ) rounding (normalForm fun r a _ => G r a) = 0
/-- A pair with entries from -128 to 127. -/
def boxed (s : (Fin (5 * 256) → Fin 256) × (Fin (6 * 256) → Fin 256)) : Pair := (fun i => (s.1 i : ℤ) - 128, fun i => (s.2 i : ℤ) - 128)
/-- The test whether the vector is the image of such a pair. -/
def short : Pair → Rho × Mat → Common.Vec 6 Fq → P Prop := fun _ a t => pure (∃ s, image a.2 (boxed s) = t)
/-- **Control.** At deviations from 1 to 7.3 this test wins. -/
def Won : Prop := ∀ σ : ℝ × ℝ, 1 ≤ σ.1 → σ.1 ≤ 7.3 → 1 ≤ σ.2 → σ.2 ≤ 7.3 → 0.9 ≤ |continuousMlwe (narrower σ) rounding (normalForm short)|

end Glaze.Game.Decision
