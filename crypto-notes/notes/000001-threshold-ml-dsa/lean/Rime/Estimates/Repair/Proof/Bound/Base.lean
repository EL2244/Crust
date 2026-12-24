import Rime.Estimates.Repair.Proof.Bound.Join
import Rime.Estimates.Repair.Proof.Bound.Small
import Rime.Estimates.Repair.Proof.Bound.SmallIdle
import Rime.Estimates.Repair.Proof.Bound.Wit
import Rime.Estimates.Repair.Proof.MoveKemShapeRun
import Rime.Estimates.Repair.Proof.OverCode
import Rime.Estimates.Repair.Proof.OverTop
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
theorem claims : Claims :=
  through (tested_holds Keygen.claims fun _ T ld => Keygen.«Sort».coded T ld le_rfl)
    Keygen.claims (Moves.lastShape tools)
theorem all : Claims ∧ Met ∧ Num.Claims ∧ Sized tested ∧ Idle tested :=
  ⟨claims, met, Num.claims, sized (fun _ => width_le) cheap claims.2.2.1, idle Idle.quiet_tested⟩
end Rime.Estimates.Repair.Bound
