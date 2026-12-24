import LedgerRules.LoadedCircuitFile
import LedgerRules.ExpandedTableGlue
/-! The rows of the loaded file hold iff the rows of the table hold. -/
namespace CompiledCircuits
open TowerField RowChecker
theorem sub_mem {A B} (h : sub' A B = true) : ∀ r ∈ A, r ∈ B := fun r m =>
  Array.mem_of_getElem? (of_decide_eq_true (Array.all_eq_true'.1 h r m))
theorem rowsG_iff (g : Glue) (w) : (∀ r ∈ rowsG g, r.Holds w) ↔ g.Sat w := by
  simp only [rowsG, Glue.Sat, List.forall_mem_append, List.forall_mem_map, Row.Holds, dotv, fadd_zero, and_assoc, eq_comm (a := T.zero)]
theorem loads_iff {b x n} (h : loads b x n = true) (w) : (glueC b).Sat w ↔ ∀ r ∈ table x n, r.Holds w := by
  simp only [loads, Bool.and_eq_true] at h
  have e : (∀ r ∈ (⟨[], []⟩ :: (rowsG (glueC b)).flatMap parts).toArray, Row.Holds w r) ↔ (glueC b).Sat w := by
    simp only [List.mem_toArray, List.forall_mem_cons, List.forall_mem_flatMap, parts_iff, rowsG_iff]; exact and_iff_right rfl
  exact ⟨fun s r m => e.2 s r (sub_mem h.2.2 r m), fun s => e.1 fun r m => s r (sub_mem h.2.1 r m)⟩
#print axioms loads_iff
end CompiledCircuits
