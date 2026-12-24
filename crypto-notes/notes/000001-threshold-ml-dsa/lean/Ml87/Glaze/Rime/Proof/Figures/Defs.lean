import Ml87.Glaze.Rime.Model.Functions
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintDefs2
-- A copy of `Rime.Proof.Figures.Defs`, cut to what is used here, with no constant changed.
/-! # Rime: the laws that the figures of rejection speak of -/
open Common Rime.Lemmas
noncomputable section
namespace Rime.Constants
open Classical Finset
open scoped ENNReal
variable {α : Type}
def moment (a : ℝ) (p q : PMF α) : ℝ≥0∞ := ∑' x, p x ^ a * q x ^ (1 - a)
/-- The probability of the event E under p. -/
def chance (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}
end Rime.Constants
