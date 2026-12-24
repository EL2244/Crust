import CoordinatorProg.BatchCoordTab
import Lang.CNames
import Lang.LogicRefl
/-! Calls, tables and names of the printed coordinator of a batch. -/
namespace Threshold.BatchCoordProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode
def linkL : List Proc := linkT.onto []
def tableL : List Table := tableT.onto []
def allL : List Proc := linkL ++ shippedL
theorem callsL0 : Calls linkT (part 4 allL 0) := by unfold Calls; kernel_rfl
theorem callsL1 : Calls linkT (part 4 allL 1) := by unfold Calls; kernel_rfl
theorem callsL2 : Calls linkT (part 4 allL 2) := by unfold Calls; kernel_rfl
theorem callsL3 : Calls linkT (part 4 allL 3) := by unfold Calls; kernel_rfl
theorem calls_in : ∀ p ∈ allL, ∀ q ∈ p.body.direct, q ∈ linkL := calls_parts callsL0 callsL1 callsL2 callsL3
theorem usesL : (allL.flatMap (·.tables)).map (fun t => tableT.find (key t.name)) = (allL.flatMap (·.tables)).map some := by kernel_rfl
theorem tables_in : ∀ p ∈ allL, ∀ t ∈ p.tables, t ∈ tableL := fun p hp t ht => Tr.found usesL t (List.mem_flatMap.2 ⟨p, hp, ht⟩)
def globalL : List String := tableL.map (·.name) ++ allL.map (·.head.name)
theorem globals_uniq : C.uniq 65521 (globalL.map key) = true := by decide +kernel
theorem globals_nodup : globalL.Nodup := nodup_of_key (C.uniq_ok globals_uniq)
/-- No local name is a global name that the procedure uses. -/
def apartL (p : Proc) : Bool := p.head.names.all fun n =>
  C.out 65521 (globalL.map key) (key n) || !((p.tables.map (·.name) ++ p.body.called).map key).contains (key n)
theorem apart_all : allL.all apartL = true := by decide +kernel
theorem tops_fine : shippedL.all (·.top) = true := by decide +kernel
def cKeys : List Nat := C.outerKeys tableL linkL shippedL
end Threshold.BatchCoordProg
