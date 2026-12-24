import LargeTables.Statement.Engine.Supply
import LargeTables.Proof.Rings.Fill

/-! # A row of chosen words -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical Ring

theorem rowOnto : RowOnto := by
  intro H σ _ _ k f h code chosen dealer meet C' used deg mem value size y v zero quiet sums
  have deg' : h.deg f = #C' + #h.used - 1 := by rw [size]; rfl
  let x (c : Fin (f + 1)) : H → k.P := k.fill h.used C' (v c).1 0
  have has (c) : ∃ m, (∀ s ∈ h.used, m s = (v c).1 s) ∧ k.Has (.id _) univ (h.deg f) (x c) m := deg' ▸ has_fill h.used C' (v c).1 0 univ
  have vals (c) : h.values univ (x c) = (v c).1 := by
    obtain ⟨m, e, hm⟩ := has c
    rw [hm.values subset_rfl deg]
    funext s
    split_ifs with hs
    exacts [e s hs, ((v c).2.1 s hs).symm]
  have inCode (c) : x c ∈ code := (mem _).2 ⟨(has c).choose_spec.2.fits, vals c ▸ (v c).2⟩
  have off (c) (j) (hj : j ∈ C') : x c j = 0 := fill_mem _ _ _ hj
  refine ⟨x, fun c => ⟨⟨inCode c, off c⟩, Subtype.ext ((value _ (inCode c)).trans (vals c)), fun hc => funext fun j => ?_⟩, fun r => ?_⟩
  · simp only [x, zero c hc]
    exact fill_zero ..
  · choose m e hm using has
    have total := Has.sum (φ := .id _) univ fun c _ => hm c
    have one := ((mem _).1 (quiet r).1).1.has deg
    have pos := card_pos.2 used
    have same := (one.ext (U := h.used) total (subset_univ C') (by rw [deg']; omega) (fun s hs => ?_) fun j hj => ?_).1
    · funext j
      simpa [Finset.sum_apply] using same j (mem_univ j)
    · have a := congrFun (congrArg Subtype.val (sums r)) s
      rw [value _ (quiet r).1, Shape.values_on _ _ _ hs] at a
      rw [a]
      simp only [one_smul, AddSubgroup.val_finset_sum, Finset.sum_apply]
      exact sum_congr rfl fun c _ => (e c s hs).symm
    · rw [(quiet r).2 j hj, sum_eq_zero fun c _ => off c j hj]

end LargeTables.Proof
