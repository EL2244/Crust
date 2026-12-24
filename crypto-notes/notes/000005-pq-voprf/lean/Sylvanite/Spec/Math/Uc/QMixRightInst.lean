import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Spec.Math.Uc.QRel
import Sylvanite.Spec.Uc.QCosts
import Sylvanite.Spec.Uc.QMixFinal
import Sylvanite.Spec.Uc.QMixOpen
import Sylvanite.Spec.Math.Final.LawsLast
/-! The answer types `RC₀` of hash calls and foreign calls, with their `Nonempty` instance. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model Function
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe
namespace QF
open Bridge Nizk Foreign
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P}
variable {QR : Type} {RR : QR → Type} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]
abbrev RC₀ (C : Consts P) (c : ClientCfg P E) (k : KeyCfg P) (QR : Type) (RR : QR → Type) :
    Z C c k QR ⊕ Foreign.FQ Digest Bytes → Type :=
  SumR (RZ C c k QR RR) (Foreign.FR (C.suite (Nz C c k)).ClientKey)
instance (x) : Nonempty (RC₀ C c k QR RR x) := by rcases x with x | _ | _ <;> infer_instance

end QF
end Sylvanite.Final.Uc
