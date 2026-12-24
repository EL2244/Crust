import Rime.Estimates.Proof.ExpandA.Math
import Rime.Estimates.Proof.ExpandA.Wit
import Rime.Estimates.Repair.Proof.Bound.Join
import Rime.Estimates.Repair.Proof.ExpandA.Hide
import Rime.Estimates.Repair.Proof.ExpandA.Join
import Rime.Estimates.Repair.Proof.ExpandA.Lift
import Rime.Estimates.Repair.Proof.ExpandA.Patch
import Rime.Estimates.Repair.Proof.ExpandA.Route
import Rime.Estimates.Repair.Proof.ExpandA.Row
import Rime.Estimates.Repair.Proof.ExpandA.Slot
import Rime.Estimates.Repair.Proof.ExpandA.SwapCarry
import Rime.Estimates.Repair.Proof.ExpandA.Turn
import Rime.Estimates.Repair.Proof.HashBytes.Clean
import Rime.Estimates.Repair.Proof.HashBytes.CleanRare
import Rime.Estimates.Repair.Proof.HashBytes.HalfTop
import Rime.Estimates.Repair.Proof.HashBytes.Laws
import Rime.Estimates.Repair.Proof.HashBytes.OneLen
import Rime.Estimates.Repair.Proof.HashBytes.Order
import Rime.Estimates.Repair.Proof.HashBytes.Stray
import Rime.Estimates.Repair.Proof.MoveKemShapeRun
import Rime.Estimates.Repair.Proof.OverTop
open Common.Hop Rime.Estimates.Repair.Bound
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Rime.Estimates.Repair.Bound
theorem steps {p : Route} (hp : p.Holds) : Steps p :=
  ⟨layers, hp.top, ⟨tools, Bound.bound layers hp.top, Whole.sounds, Whole.tabled tools, Whole.strays tools, Whole.orders, Whole.cleans,
    Whole.rares tools, Whole.halves tools, Whole.back tools, Whole.laws, Whole.row tools lasts, Whole.behind tools lasts, Encoding.oneToOne⟩,
    Hid.hides tools facts.2.2, Swap.exact tools, Patched.plants tools hp, Slot.slotting tools, passing tools hp, commutes⟩
theorem through {p : Route} (hp : p.Holds) : Through p :=
  have key := Keygen.claims
  ⟨facts, bound (steps hp), counted_of (steps hp), quantum_of (steps hp), host,
    rows_of tools lasts hp shapes key.2.2.2.1 (Moves.lastShape tools) key.2.2.2.2.1 key.2.2.2.2.2, lifts⟩
theorem holds : tested.Holds :=
  tested_holds (Bound.tested_holds Keygen.claims fun _ T ld => Keygen.«Sort».coded T ld le_rfl)
    Keygen.claims.2.2.1
theorem claims : Claims := through holds
theorem witnessed : Witnessed := ⟨Swap.carried tools (Slot.slotting tools), tied, needed⟩
end Rime.Estimates.Repair.Wide
