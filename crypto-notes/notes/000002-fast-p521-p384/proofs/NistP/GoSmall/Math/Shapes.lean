import NistP.GoSmall.Math.Ecdsa
import NistP.Spec.P384
import NistP.Spec.P521
/-! # Shapes (those in use are decided in `Trace/Files`) -/
namespace NistP.GoSmall

/-- As `newCurve` fills it in. -/
def shapeOf (C : Curve) (columns count : ℕ) : Shape := ⟨columns, (C.bits + columns - 1) / columns, count, 0, 0⟩

theorem suits384 : ∀ x ∈ [(5, 8), (4, 16), (64, 1)], Suits P384 (shapeOf P384 x.1 x.2) := by decide +kernel

/-- A control: one column is not covered. -/
example : ¬ Suits P521 (shapeOf P521 1 8) := fun h => absurd h.1.small (by decide +kernel)

end NistP.GoSmall
