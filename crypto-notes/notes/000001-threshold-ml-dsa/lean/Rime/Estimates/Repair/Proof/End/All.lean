import Rime.Estimates.Repair.Proof.Costs.Cd
import Rime.Estimates.Repair.Proof.End.Count
import Rime.Estimates.Repair.Proof.End.Rows
import Rime.Estimates.Repair.Proof.End.Small
import Rime.Estimates.Repair.Proof.ExpandA.RouteCd
import Rime.Estimates.Repair.Proof.ExpandA.Top
import Rime.Estimates.Repair.Proof.Guarded.TopCd
import Rime.Proof.End.Faces.Count
open Rime.Estimates.Bound Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Costs
namespace Rime.Estimates.Repair.End
variable [Caps]
open Rime.Estimates.Repair.Keygen
/-- The end in key-only forgery: rows, counts and numbers. -/
theorem claims : Claims :=
  have top := digested_holds (digested_key outlasts (Still.Keygen.shell tools)) (grows _) (Cd.profiled tools) Cd.flat Cd.sorts
  ⟨weights, flats, rows Wide.holds, rows (Wide.digested_holds top (Cd.profiled tools)), own tested_weighed,
    own digested_weighed, sizes, sized (fun _ => width_le) cheap Bound.claims.2.2.1,
    sized (fun _ _ => (by norm_num : 2 ≤ 8)) cheap_digested digest_claims.1.2.2.1,
    sizedLax (fun _ => width_le) cheap Strict.claims.2.2.1,
    sizedLax (fun _ _ => (by norm_num : 2 ≤ 8)) cheap_digested Strict.digest_claims.2.2.1⟩
/-- The premises of these numbers can be met. -/
theorem witnessed : Witnessed := ⟨idle Idle.quiet_tested, idle quiet_digested, idleLax Idle.quiet_tested,
  idleLax quiet_digested, Costs.endNeeded⟩
end Rime.Estimates.Repair.End
