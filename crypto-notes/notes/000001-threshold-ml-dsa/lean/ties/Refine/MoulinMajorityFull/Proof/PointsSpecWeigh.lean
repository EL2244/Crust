import Refine.MoulinMajorityFull.Proof.PointsLaws
import Refine.MoulinMajorityFull.Proof.PointsSpecBase
import Rust.MoulinMajorityFull.Funs.Shamir
open moulin_majority_full.shamir
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit X [Fact m.Prime] in
theorem pts_weighL_take_min {K : Type} [_root_.Field K] (a b : List K) :
    weighL (a.take (min a.length b.length)) (b.take (min a.length b.length)) = weighL a b := by
  rw [weighL_eq, weighL_eq]
  simp only [List.length_take]
  have h1 : min (min (min a.length b.length) a.length) (min (min a.length b.length) b.length) = min a.length b.length := by
    omega
  rw [h1]
  refine sum_congr rfl fun i hi => ?_
  have hi : i < min a.length b.length := by simpa using hi
  have ha : i < a.length := by omega
  have hb : i < b.length := by omega
  simp [List.getD_eq_getElem?_getD, hi, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]

omit X in
@[step] theorem points_weigh_spec (L : Laws I m) (w c : Slice F) (hw : Goods L w.val) (hc : Goods L c.val)
    (hn : min w.val.length c.val.length < 2 ^ 32) :
    weigh I w c ⦃ r => L.good r ∧ L.val r = weighL (w.val.map L.val) (c.val.map L.val) ⦄ := by
  unfold weigh
  have key : ∀ count : Usize, count.val = min w.val.length c.val.length →
      (do
        let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := count } w
        let s1 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := count } c
        I.dot s s1) ⦃ r => L.good r ∧ L.val r = weighL (w.val.map L.val) (c.val.map L.val) ⦄ := by
    intro count hcount
    step as ⟨s, hs⟩
    step as ⟨s1, hs1⟩
    have e1 : s.val = w.val.take count.val := by rw [hs]; simp [List.slice]
    have e2 : s1.val = c.val.take count.val := by rw [hs1]; simp [List.slice]
    refine spec_mono (L.dot s s1 (fun x hx => hw x (List.mem_of_mem_take (e1 ▸ hx)))
      (fun x hx => hc x (List.mem_of_mem_take (e2 ▸ hx))) (by rw [e1, e2]; simp; omega)) ?_
    rintro r ⟨hg, hv⟩
    refine ⟨hg, ?_⟩
    rw [hv, dotOf_eq_weighL, e1, e2, hcount, List.map_take, List.map_take]
    have := pts_weighL_take_min (w.val.map L.val) (c.val.map L.val)
    simpa using this
  by_cases h : w.len < c.len
  · simp only [h, if_true, bind_tc_ok]
    exact key _ (by simp at h ⊢; omega)
  · simp only [h, if_false, bind_tc_ok]
    exact key _ (by simp at h ⊢; omega)

end Refine.MoulinMajorityFull
