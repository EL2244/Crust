import Sylvanite.Spec.Passwords.Claims
import Sylvanite.Spec.Uc.Claims
/-! The OPRF's term in games without an honest key. -/
open ENNReal
namespace Sylvanite
open Final

/-- The statistical part of `Uc.bound`. -/
noncomputable def Final.Uc.ucStat (k : Numbers) (n : Count) (T : ℕ) : ℝ≥0∞ := 2 * k.client n.start T + n.start / 2 ^ 126

/-- An OPRF term without assumptions. -/
def Pw.plainly {Leak : Type} (fits : Count → ℕ × ℕ → ℕ → Prop) (ε : Count → ℕ → ℝ≥0∞) : Pw.Oprf Rom Leak :=
  ⟨fits, fun _ _ n _ t => ε n t⟩

end Sylvanite
