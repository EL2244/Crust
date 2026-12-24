import Refine.Mqom.Proof.Tree
import Refine.Mqom.Proof.Pairs
/-! Trees with a hidden leaf, as lists -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

variable (f : Fns P) (key : Nat → K) {i d : Nat}

theorem isSome_opened (z : Nat → K) {j : Nat} (hj : j < 2 ^ d) (hn : j ≠ i % 2 ^ d) :
    ((opened f key i z d).get j).isSome := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    rw [opened_succ]
    rw [Tree.mod_succ] at hn
    by_cases hl : j < 2 ^ d
    · split <;> rename_i hb <;> rw [Tree.get_node_left _ _ hl]
      · simp [Tree.get_map]
      · exact ih hl (by simpa [hb] using hn)
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 2 ^ d := ⟨j - 2 ^ d, by omega⟩
      have hj : j < 2 ^ d := by omega
      split <;> rename_i hb <;> rw [Tree.get_node_right _ _ hj]
      · exact ih hj (by simpa [hb] using hn)
      · simp [Tree.get_map]

theorem toList_opened {β : Type} (z : Nat → K) (hi : i < 2 ^ d) (a : β) (g : K → β) :
    ((opened f key i z d).map (·.elim a g)).toList = (((opened f key i z d).map (·.getD 0)).toList.map g).set i a := by
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < 2 ^ d
  · rw [getElem?_toList _ hj, Tree.get_map]
    by_cases hn : i = j
    · subst hn
      rw [get_opened, List.getElem?_set_self (by simpa [length_toList])]; rfl
    · rw [List.getElem?_set_ne hn, List.getElem?_map, getElem?_toList _ hj, Tree.get_map]
      have := isSome_opened f key (i := i) z hj (by rw [Nat.mod_eq_of_lt hi]; omega)
      revert this
      cases (opened f key i z d).get j <;> simp
  · rw [List.getElem?_eq_none (by simpa [length_toList] using hj), List.getElem?_eq_none (by simpa [length_toList] using hj)]

theorem sum_set (l : List K) {i : Nat} (hi : i < l.length) (a : K) : (l.set i ((l.set i a).sum)).sum = a := by
  have (b : K) : (l.set i b).sum = (l.take i).sum + (b + (l.drop (i + 1)).sum) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hi, List.sum_append, List.sum_cons]
  rw [this, this]; grind

end Refine.Mqom
