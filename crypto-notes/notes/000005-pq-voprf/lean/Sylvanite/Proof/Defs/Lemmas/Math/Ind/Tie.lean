import Sylvanite.Spec.Ind.Claims
import Sylvanite.Spec.Lemmas.Math.Final.ClientSym
import Sylvanite.Spec.Math.Final.TransferRefine
import Sylvanite.Spec.Sponge.Emul
/-! `classical` on `pure` and `coin`. -/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Final.Scheme Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {G α : Type} {RG : G → Type} {M : Model Q R} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
/-! ### Classical programs -/

@[simp] theorem classical_pure (a : α) : classical M (.pure a : (rom Q R).Adv G RG α) = .pure a := rfl
@[simp] theorem classical_pure' (a : α) : classical M (pure a : (rom Q R).Adv G RG α) = pure a := rfl
@[simp] theorem classical_coin (p : PMF α) : classical M (coin p : (rom Q R).Adv G RG α) = coin p := rfl
end Sylvanite.Ind
