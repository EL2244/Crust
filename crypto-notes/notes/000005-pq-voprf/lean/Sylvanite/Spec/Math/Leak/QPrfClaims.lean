import Sylvanite.Spec.Math.Leak.QPrfOuter
import Sylvanite.Spec.Math.Leak.QServers
import Sylvanite.Spec.Math.Final.LazyNear
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Leak.Data
/-! `innerL u`: the PRF simulator with the simulator's keys `parK`, for the leakage of the code. -/
open ENNReal
namespace Sylvanite.Final.QPrfL
open Model Scheme Bridge Suite Suite.QPrf QPrf Setting Leak
open Quantum
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) {T : Setting C N}
  (kept : Kept C N) (κ : T.PrfKit) {M : Reg Bytes} {α : Type}

variable (M) in
noncomputable abbrev innerL (u : ℕ) :=
  prfSim T (κ.X u) (parK L T (standIn κ.π) (κ.points u)) (T.regI M) (κ.phys u)

end Sylvanite.Final.QPrfL
