import Mathlib
/-! K-wise systematic families of functionals. -/
namespace LowDegreeOracle
/-- any at most K of the points e w are linearly independent (every K: a systematic code) -/
def Sys (F : Type*) {W Φ : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] (e : W → Φ) (K : ℕ) : Prop :=
  ∀ l : W →₀ F, l.support.card ≤ K → Finsupp.linearCombination F e l = 0 → l = 0
end LowDegreeOracle
