import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Plan
/-! # Keys and shares: the verdict outside the budget, and the place of a kept share -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Adaptive.Sessions (Shares)
open Moulin.Proof.Box (Ora X Finds)
variable {G : Setup} {V : Type} {D : Form G V}

theorem sighted_lost (o : (z : Ora) → z.Ans) (a : Guess) (s : Seats D) (b : ¬ (Budget s.log ∧ Fed s.log)) : fixed o (sighted a s) true = 0 := by
  cases a with
  | key no x =>
    simp only [sighted]
    cases s.recs[no]? with
    | none => exact PMF.pure_apply_of_ne _ _ (by simp)
    | some key => exact PMF.pure_apply_of_ne _ _ fun e => b (of_decide_eq_true e.symm).2.2
  | modP no x => exact PMF.pure_apply_of_ne _ _ fun e => b (of_decide_eq_true e.symm).2
  | modQ no x => exact PMF.pure_apply_of_ne _ _ fun e => b (of_decide_eq_true e.symm).2
/-- The kept share number no stands at its place among all stored shares. -/
theorem place_at {l : Shares G} {keep : KeyInfo → Bool} {no y} (h : (l.filter (keep ·.2.1))[no]? = some y) :
    l[placeIn ((l.filter (keep ·.2.1)).map (·.2.1)) (l.map fun y => (y.1, y.2.1)) no]? = some y := by
  have e : ((l.map fun y => (y.1, y.2.1)).zipIdx.filter (·.1.2 ∈ (l.filter (keep ·.2.1)).map (·.2.1))) =
      (l.zipIdx.filter (keep ·.1.2.1)).map (Prod.map (fun y => (y.1, y.2.1)) id) := by
    rw [List.zipIdx_map, List.filter_map]
    refine congrArg _ (List.filter_congr fun x m => ?_)
    have m := List.fst_mem_of_mem_zipIdx m
    rw [Bool.eq_iff_iff]
    simp only [comp, Prod.map, decide_eq_true_eq, List.mem_map, List.mem_filter]
    exact ⟨fun ⟨z, u, v⟩ => v ▸ u.2, fun u => ⟨x.1, ⟨m, u⟩, rfl⟩⟩
  have f : l.filter (keep ·.2.1) = (l.zipIdx.filter (keep ·.1.2.1)).map Prod.fst := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 l, List.filter_map]
    rfl
  rw [placeIn, e, List.getElem?_map]
  rw [f, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  rw [hx]
  exact List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 (List.mem_of_getElem? hx)).1
end MoulinMajority.Adaptive.Sealed.OnBytes
