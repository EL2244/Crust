import Sylvanite.Spec.Code.Final.Defined
import Sylvanite.Proof.Impl.Final.Claims
import Sylvanite.Spec.Final.Defined
/-! The claims of Spec/Final/Defined.lean for the functions of code/core/src/api.rs. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)
  [Nonempty (Fin (C.suite N).P.m)] (k : Numbers) (f t : ℕ)

variable {D id k f t}

theorem defined (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec)
    (s : D.Defined noAttempt ((D.spec.mapLeak noAttempt).play D.good Rom) k f t) :
    Defined D id k f t := fun twice h => apiPlay_eq r twice h ▸ s

end Sylvanite.Impl.Code
