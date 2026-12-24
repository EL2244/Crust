import Rime.Estimates.Repair.Proof.Bound.Cd
import Rime.Estimates.Repair.Proof.ExpandA.RouteCd
import Rime.Estimates.Repair.Proof.HashBytes.All
import Rime.Estimates.Repair.Proof.JoinTop
open Rime.Estimates.Repair.Bound
namespace Rime.Estimates.Repair.Join
variable [Caps]
open Rime.Estimates.Repair.Keygen
theorem digested : Digested :=
  have top := digested_holds (digested_key outlasts (Still.Keygen.shell tools)) (grows _) (Cd.profiled tools) Cd.flat
    Cd.sorts
  have hp := Wide.digested_holds top (Cd.profiled tools)
  ⟨Whole.claims_from (Bound.bound layers top), Wide.through hp, through hp⟩
end Rime.Estimates.Repair.Join
