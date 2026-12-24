import Rime.Estimates.Repair.Proof.Bound.Join
import Rime.Estimates.Repair.Proof.Guarded.Row
import Rime.Estimates.Repair.Proof.Guarded.Small
import Rime.Estimates.Repair.Proof.Guarded.WitMet
import Rime.Estimates.Repair.Proof.MoveKemShapeRun
import Rime.Estimates.Repair.Proof.OverCode
import Rime.Estimates.Repair.Proof.OverTop
open Rime.Estimates.Repair.Bound
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
variable [Caps]
open Rime.Estimates.Repair.Bound
theorem through_of {p : Route} (hp : p.Holds) (key : Keygen.Claims) (last : Moves.LastShape) : Through p :=
  through hp shapes layers Common.Hop.lasts key.2.2.2.1 last key.2.2.2.2.1 key.2.2.2.2.2
theorem claims : Claims :=
  through_of (tested_holds Keygen.claims fun _ T ld => Keygen.«Sort».coded T ld le_rfl)
    Keygen.claims (Moves.lastShape tools)
theorem all : Claims ∧ Wit.Claims ∧ Sized Bound.tested ∧ Idle Bound.tested :=
  ⟨claims, Wit.claims, sized (fun _ => width_le) cheap claims.2.2.1, idle Idle.quiet_tested⟩
end Rime.Estimates.Repair.Strict
