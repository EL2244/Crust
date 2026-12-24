import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
namespace Refine.MoulinMajorityFull.Packed

theorem setSlice_mid {β : Type} (A M M' C : List β) (h : M'.length = M.length) :
    (A ++ M ++ C).setSlice! A.length M' = A ++ M' ++ C := by
  simp only [List.setSlice!, List.length_append]
  have e1 : List.take A.length (A ++ M ++ C) = A := by simp [List.append_assoc, List.take_left']
  have e2 : min M'.length (A.length + M.length + C.length - A.length) = M'.length := by omega
  rw [e1, e2, List.take_of_length_le (le_refl _), List.append_assoc A M C, h, List.drop_append]
  simp [List.drop_eq_nil_of_le]

theorem flatMap_update {α β : Type} (l : List α) (hl : l.Nodup) (f g : α → List β) {p : ℕ} (hp : p < l.length)
    (hfg : ∀ a ∈ l, a ≠ l[p] → f a = g a) (hlen : (g l[p]).length = (f l[p]).length) :
    l.flatMap g = (l.flatMap f).setSlice! ((l.take p).flatMap f).length (g l[p]) := by
  have hsplit : l = l.take p ++ [l[p]] ++ l.drop (p + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hnd := hl
  rw [hsplit] at hnd
  have ht : ∀ a ∈ l.take p, a ≠ l[p] := fun a ha e => by
    have := List.nodup_append.1 ((List.nodup_append.1 hnd).1)
    exact this.2.2 a ha l[p] (List.mem_singleton_self _) e
  have hd : ∀ a ∈ l.drop (p + 1), a ≠ l[p] := fun a ha e => by
    have := (List.nodup_append.1 hnd).2.2
    exact this l[p] (List.mem_append_right _ (List.mem_singleton_self _)) a ha e.symm
  have fA : (l.take p).flatMap g = (l.take p).flatMap f :=
    List.flatMap_congr fun a ha => (hfg a (List.mem_of_mem_take ha) (ht a ha)).symm
  have fC : (l.drop (p + 1)).flatMap g = (l.drop (p + 1)).flatMap f :=
    List.flatMap_congr fun a ha => (hfg a (List.mem_of_mem_drop ha) (hd a ha)).symm
  have eg : l.flatMap g = (l.take p).flatMap g ++ g l[p] ++ (l.drop (p + 1)).flatMap g := by
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_singleton]
  have ef : l.flatMap f = (l.take p).flatMap f ++ f l[p] ++ (l.drop (p + 1)).flatMap f := by
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_singleton]
  rw [eg, ef, fA, fC]
  exact (setSlice_mid _ _ _ _ hlen).symm
end Refine.MoulinMajorityFull.Packed
