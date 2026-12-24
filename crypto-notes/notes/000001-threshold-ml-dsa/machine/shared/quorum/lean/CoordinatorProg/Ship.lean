import CoordinatorProg.Cost
import CoordinatorProg.ShipB
import MoulinProg.StaticC
import Lang.Link
import Lang.WfSound
import Lang.Heap
import Lang.CTime
/-! What holds of the printed coordinator. -/
namespace Threshold.CoordinatorProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode

/-- **Linking.** The entry with Keccak in the place of xof has the events of the entry under the oracle Keccak. -/
theorem linked (O : Oracle) (e : PhaseEntry) (ins : List Bytes) :
    trace O (phaseEntry e).link ins = expand (trace keccakOracle (phaseEntry e) ins) := link_trace O _ (phaseEntry_bare e).2 ins
theorem aparts : plainL.all (fun p => JPf.marked p.head.name || JPf.apartHere p.body) = true ∧ allE.all (JPf.apartHere ·.body) = true := by
  decide +kernel
/-- Keccak itself is not called beside xof. -/
theorem apart (e : PhaseEntry) : KemApart.apart (phaseEntry e).body = true :=
  JPf.apart_of inner (List.all_eq_true.1 aparts.1) _ (outer e) (List.all_eq_true.1 aparts.2 _ (mem_all e))
/-- The printed program is the list of the linked entries. -/
theorem shipped : shippedR = [coordinator.open, coordinator.take, coordinator.next, coordinator.call, claims, disputeCoord.open, disputeCoord.take, disputeCoord.next, disputeCoord.call].map (·.link) ∧
    [coordinator.open, coordinator.take, coordinator.next, coordinator.call, claims, disputeCoord.open, disputeCoord.take, disputeCoord.next, disputeCoord.call] =
      [PhaseEntry.r_open, .r_take, .r_next, .r_call, .r_claim, .h_open, .h_take, .h_next, .h_call].map phaseEntry := ⟨rfl, rfl⟩
/-- It passes the static check on which the printer rests. -/
theorem printable : (Program.check shippedR).isOk = true :=
  check_ok (L := linkL) (List.all_eq_true.1 fine) calls_in (List.all_eq_true.1 tops_fine) tables_in globals_nodup
    fun p hp n h => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 apart_all p hp) n h)).imp
      (fun o m => C.out_ok o (List.mem_map_of_mem m)) not_mem
/-- Values of the printed entries fit their static widths, and stores and replies are bytes. -/
theorem widths (O : Oracle) (p : Proc) (hp : p ∈ shippedR) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) : trace O p.tight ins = trace O p ins ∧ ∀ e ∈ trace O p ins, e.Words :=
  widths_sound printable hp hi fun _ _ _ _ => rfl
/-- Arrays passed by reference, as in the printed text, give the same events. -/
theorem references (O : Oracle) (p : Proc) (hp : p ∈ shippedR) (ins : List Bytes) :
    heapTrace O p ins = trace O p ins := references_sound printable hp O ins
/-- The tree from which the C text is printed, run by the rules of C99, has the events of a call that does not fault. -/
theorem printed (O : Oracle) (p : Proc) (hp : p ∈ shippedR) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) :
    C.events O p ins = marks O p ins := C.printed_sound printable hp O hi hn
/-- In the C text, names and the numbers of the trees stand for the same things, and no name hides another. -/
theorem names_match (P : Program) (h : Program.check shippedR = .ok P) : C.Names P := c_names h
/-- Each path ends with a commit and a reply, so the arrays pub and sec are the store. -/
theorem closes (e : PhaseEntry) : JPf.closes 200 true (JPf.flat (phaseEntry e).body) = true := by cases e <;> decide +kernel
end Threshold.CoordinatorProg
