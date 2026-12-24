import Sylvanite.Spec.Code.Final.Claims
import Sylvanite.Spec.Final.QClaims
/-! The games of code/core/src/api.rs against quantum adversaries. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final Bridge Hash Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)

/-- The hash function of the API is uniformly random, and the adversary queries it in superposition. -/
noncomputable def qapiPlay (twice : Bool) (h : ∀ O, Hashing O) (M : Reg Bytes) :
    Play (Qrom M) (Option Bool) := qplayMean (fun O => api D id twice (h O)) D.good M

end Sylvanite.Impl.Code
