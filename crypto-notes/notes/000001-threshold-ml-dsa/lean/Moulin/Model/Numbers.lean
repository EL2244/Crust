import Common.Dist
import Shared.Gauss.Lemmas.RimeDefs
import Shared.Gauss.Hints.HintRing
/-! # Gaussians with a real centre, and a coin -/
open Common
noncomputable section
namespace Shared.Gauss.Numbers
open Classical Finset
open scoped ENNReal
variable {α : Type}
def chance (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}
def avg (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * f x
/-- A pair of real vectors. -/
abbrev RealPair := Vec 5 ℝ × Vec 6 ℝ
/-- The discrete Gaussian on pairs with widths `s₁` and `s₂` and the real centre `m`. -/
def gaussAt (s₁ s₂ : ℝ) (m : RealPair) : PMF Pair :=
  do pure (← each _ fun i => gauss s₁ (m.1 i), ← each _ fun i => gauss s₂ (m.2 i))
def onCoset (A : Mat) (p : PMF Pair) (w : Vec 6 Fq) : PMF Pair := given p (Common.image A · = w)
/-- A bit that is true with probability `r`, cut to `[0, 1]`. -/
def coin (r : ℝ) : PMF Bool := Mldsa.Rime.coin (.ofReal r)

end Shared.Gauss.Numbers
