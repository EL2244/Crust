import Common.Tools.Encoding
import Moulin.Proof.Lines.Chain.DitherEval
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal

section Writes
variable {ι X Y : Type} {i : DecidableEq X} {y : ι → X} (o : ι → Y)
theorem writes_off {x : X} (L : List ι) (h : ∀ j ∈ L, y j ≠ x) (T : X → Option Y) :
    L.foldl (fun T j => update T (y j) (some (o j))) T x = T x := by
  induction L generalizing T with
  | nil => rfl
  | cons a L ih =>
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _).trans (update_of_ne (h a List.mem_cons_self).symm ..)
theorem writes_at (inj : Injective y) {j : ι} (L : List ι) (h : j ∈ L) (T : X → Option Y) :
    L.foldl (fun T j => update T (y j) (some (o j))) T (y j) = some (o j) := by
  induction L generalizing T with
  | nil => cases h
  | cons a L ih =>
    by_cases e : j ∈ L
    · exact ih e _
    · obtain rfl := (List.mem_cons.1 h).resolve_right e
      exact (writes_off o L (fun k hk u => e ((inj u : k = j) ▸ hk)) _).trans (update_self ..)
end Writes

theorem sorted_injective {α : Type} {n : ℕ} {l : List α} (k : l.Nodup) (h : n ≤ l.length) (le : α → α → Bool) (d : α) :
    Injective fun j : Fin n => (l.mergeSort le).getD j d := fun j j' e => by
  have len (j : Fin n) : j.val < (l.mergeSort le).length := by rw [List.length_mergeSort]; exact j.2.trans_le h
  simp only [List.getD_eq_getElem _ _ (len _)] at e
  exact Fin.ext (((List.mergeSort_perm l le).nodup_iff.2 k).getElem_inj_iff.1 e)
theorem least_injective (r A wt) : Injective (least r A wt) :=
  sorted_injective (List.nodup_finRange 8192) ((by decide : 16 ≤ 8192).trans_eq List.length_finRange.symm) _ 0
attribute [local irreducible] least
theorem points_injective {A : Mat} (h : Apart A) (r mu wt) : Injective (points r A mu wt) := fun j j' e => by
  refine least_injective r A wt (by_contra fun n => h wt _ _ n ?_)
  have := bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _)
    ((w1Encode_form _).symm.trans ((List.append_cancel_left e).trans (w1Encode_form _)))
  exact funext fun i => ZMod.val_injective 16 (congrFun this i)
theorem point_ne_take (r A mu wt j) (o : Out) : points r A mu wt j ≠ take 48 o := fun e => by
  have := congrArg List.length e
  rw [points, List.length_append, w1Encode_form, bitPack_length, take, List.length_take] at this
  omega

theorem pick_put {A : Mat} (h : Apart A) (g r set mu wt) (o : Fin 16 → Out) :
    pickOf g r A (set.put (points r A mu wt) o) mu wt = pickAt g r A set wt o := by
  have at_point (j) : rd g (set.put (points r A mu wt) o) (points r A mu wt j) = o j := by
    rw [rd, Cover.put, writes_at o (points_injective h r mu wt) _ (List.mem_finRange j)]; rfl
  have at_take (v) : rd g (set.put (points r A mu wt) o) (take 48 v) = rd g set (take 48 v) := by
    rw [rd, Cover.put, writes_off o _ fun j _ => point_ne_take r A mu wt j v]; rfl
  simp only [pickOf, pickAt, at_point, at_take]
end Moulin.Proof.Lines.Chain.Dither
