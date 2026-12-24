import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Spec.Passwords.CrowdOffline
/-! Code games in which each call first counts a fee. -/
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {η G α : Type} {RG : G → Type}
/-- As `Game.charged`. -/
def CodeGame.charged (c : CodeGame η G RG α) (τ : ℕ → c.σ → c.σ) (fee : G → ℕ) : CodeGame η G RG α :=
  { c with tick := τ, step := fun q s => c.step q (τ (fee q) s) }

end Sylvanite.Impl.Pw
