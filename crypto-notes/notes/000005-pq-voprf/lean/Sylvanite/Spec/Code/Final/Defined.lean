import Sylvanite.Spec.Code.Final.Claims
import Sylvanite.Spec.Final.Defined
/-! The claims of Spec/Final/Defined.lean for the functions of code/core/src/api.rs. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)
  [Nonempty (Fin (C.suite N).P.m)] (k : Numbers) (f t : ℕ)

def Defined : Prop := ∀ twice h, D.Defined noAttempt (apiPlay D id twice h) k f t

end Sylvanite.Impl.Code
