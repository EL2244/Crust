import CoordinatorProg.BatchCoordCost
import CoordinatorProg.BatchCoordShipB
import CoordinatorProg.BatchCoordShipC
import CoordinatorProg.BatchCoordShipD
import MoulinProg.StaticC
import Lang.Link
import Lang.WfSound
import Lang.Heap
import Lang.CTime
/-! What holds of the printed coordinator of a batch. -/
namespace Threshold.BatchCoordProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode

/-- **Linking.** The entry with Keccak in the place of xof has the events of the entry under the oracle Keccak. -/
theorem linked (O : Oracle) (e : BatchEntry) (ins : List Bytes) :
    trace O (batchEntry e).link ins = expand (trace keccakOracle (batchEntry e) ins) := link_trace O _ (batchEntry_bare e).2 ins
theorem aparts : plainL.all (fun p => JPf.marked p.head.name || JPf.apartHere p.body) = true ∧ allE.all (JPf.apartHere ·.body) = true := by
  decide +kernel
/-- Keccak itself is not called beside xof. -/
theorem apart (e : BatchEntry) : KemApart.apart (batchEntry e).body = true :=
  JPf.apart_of inner (List.all_eq_true.1 aparts.1) _ (outer e) (List.all_eq_true.1 aparts.2 _ (mem_all e))
/-- The printed program is the list of the linked entries. -/
theorem shipped : shippedL = [batchCoord.open, batchCoord.note, batchCoord.sheet, batchCoord.form, batchCoord.load, batchCoord.list, batchCoord.tell, batchCoord.step, batchCoord.same].map (·.link) ∧
    [batchCoord.open, batchCoord.note, batchCoord.sheet, batchCoord.form, batchCoord.load, batchCoord.list, batchCoord.tell, batchCoord.step, batchCoord.same] =
      [BatchEntry.l_open, .l_note, .l_sheet, .l_form, .l_load, .l_list, .l_tell, .l_step, .l_same].map batchEntry := ⟨rfl, rfl⟩
/-- It passes the static check on which the printer rests. -/
theorem printable : (Program.check shippedL).isOk = true :=
  check_ok (L := linkL) (all_parts fine0 fine1 fine2 fine3) calls_in (List.all_eq_true.1 tops_fine) tables_in globals_nodup
    fun p hp n h => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 apart_all p hp) n h)).imp
      (fun o m => C.out_ok o (List.mem_map_of_mem m)) not_mem
/-- Values of the printed entries fit their static widths, and stores and replies are bytes. -/
theorem widths (O : Oracle) (p : Proc) (hp : p ∈ shippedL) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) : trace O p.tight ins = trace O p ins ∧ ∀ e ∈ trace O p ins, e.Words :=
  widths_sound printable hp hi fun _ _ _ _ => rfl
/-- Arrays passed by reference, as in the printed text, give the same events. -/
theorem references (O : Oracle) (p : Proc) (hp : p ∈ shippedL) (ins : List Bytes) :
    heapTrace O p ins = trace O p ins := references_sound printable hp O ins
/-- The tree from which the C text is printed, run by the rules of C99, has the events of a call that does not fault. -/
theorem printed (O : Oracle) (p : Proc) (hp : p ∈ shippedL) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) :
    C.events O p ins = marks O p ins := C.printed_sound printable hp O hi hn
/-- In the C text, names and the numbers of the trees stand for the same things, and no name hides another. -/
theorem names_match (P : Program) (h : Program.check shippedL = .ok P) : C.Names P := c_names h
/-- Each path ends with a commit and a reply, so the arrays pub and sec are the store. -/
theorem closes (e : BatchEntry) : JPf.closes 200 true (JPf.flat (batchEntry e).body) = true := by cases e <;> decide +kernel
end Threshold.BatchCoordProg
