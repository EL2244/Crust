import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
import Shared.Gauss.Lemmas.RimeDefsGraupel
open Common
/-! # Graupel's reductions: two draws

The file defines the draw of a noisy nonce and a coin with a real rate. The ideal signer and its simulator use them. -/
noncomputable section
namespace Graupel.Proof.Figures
open Classical Finset
open scoped ENNReal
variable {α : Type}
def avg (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * f x
/-- A pair of integer vectors of the shape of a key. Each coefficient is a discrete Gaussian at its centre in `m`, of
width `s₁` in the first part and `s₂` in the second. -/
def gaussAt (s₁ s₂ : ℝ) (m : RealPair) : PMF Pair :=
  do pure (← each _ fun i => gauss s₁ (m.1 i), ← each _ fun i => gauss s₂ (m.2 i))
/-- True with chance `r`, cut to the range from 0 to 1. -/
def coin (r : ℝ) : PMF Bool := Shared.MldsaGraupel.Rime.coin (.ofReal r)

end Graupel.Proof.Figures
