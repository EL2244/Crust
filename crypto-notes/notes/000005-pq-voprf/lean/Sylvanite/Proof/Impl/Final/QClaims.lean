import Sylvanite.Spec.Code.Final.QClaims
import Sylvanite.Proof.Impl.Final.Claims
import Sylvanite.Proof.Math.Quantum.QLeak
/-! The games of code/core/src/api.rs against quantum adversaries. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final Bridge Hash Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

/-- A claim about games holds for those of the API. -/
def QHolds {M : Reg Bytes} (claim : Play (Qrom M) (Option Bool) → Prop) : Prop :=
  ∀ twice h, claim (qapiPlay D id twice h M)

variable {D id}

theorem qapiPlay_eq (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec) (twice h M) :
    qapiPlay D id twice h M = D.qplay noAttempt M :=
  qplayMean_eq (fun O => r O (h O) twice) D.good M

theorem qholds (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec) {M claim}
    (s : claim (D.qplay noAttempt M)) : QHolds D id claim := fun twice h => qapiPlay_eq r twice h M ▸ s

end Sylvanite.Impl.Code
