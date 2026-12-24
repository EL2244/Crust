import Refine.MoulinMajorityFull.Proof.LinkPadsLoop
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.QuorumCalls
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset Refine.MoulinMajorityFull.LinkMath
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def sidePlaces (t : MoulinMajority.Task G) (s : Side) : Finset ℕ := Finset.Ico (placesOf t s).1 (placesOf t s).2

theorem add_pad_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)
    (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (x : link.Link) {t : MoulinMajority.Task G} (hcr : QuorumIs x.quorum.val t) (hs : Small t) (side : Side) (values : Slice F)
    (label : Str) (pad : link.Pad) (st : ℕ → MoulinMajority.Stream) (hin : x.place.val ∈ sidePlaces t side)
    (hst : ∀ q : Usize, q.val ∈ sidePlaces t side → q.val ≠ x.place.val → x.pad_stream label pad q ⦃ s => Opens s (st q.val) ⦄)
    (hc : values.val.length ≤ 2 ^ 21) (hu : ∀ p ∈ sidePlaces t side, p ≠ x.place.val → (st p).Unspent' m 0 values.val.length)
    (hg : ∀ v ∈ values.val, L.good v) :
    x.add_pad I side values label pad ⦃ r => r.val.length = values.val.length ∧ (∀ v ∈ r.val, L.good v) ∧
      ∀ k < values.val.length, (r.val.map L.val).getD k 0 = (values.val.map L.val).getD k 0 +
        padOn x.place.val (sidePlaces t side) (padAt m st k) (padAt m st k) ⦄ := by
  unfold link.Link.add_pad
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_places_spec hcr hs side as ⟨r, h1, h2⟩
  have hle := placesOf_le t side
  simp only [sidePlaces, Finset.mem_Ico] at hin
  have e1 : r.start ≤ x.place := by scalar_tac
  have e2 : x.place < r.end := by scalar_tac
  simp only [massert, e1, e2, if_true, bind_tc_ok]
  step with link.others_spec r x.place (by scalar_tac) as ⟨os, hos⟩
  have mem : ∀ q ∈ os.val, q.val ∈ sidePlaces t side ∧ q.val ≠ x.place.val := by
    intro q hq
    have : q.val ∈ othersUpTo r.start.val (r.end.val - r.start.val) x.place.val := by
      rw [← hos]; exact List.mem_map_of_mem hq
    simp only [othersUpTo, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at this
    simp only [sidePlaces, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, this.2⟩
  unfold link.Link.add_pads
  refine spec_mono (add_pads_outer_spec L hw x label pad (alloc.vec.Vec.deref os) st
    (fun q hq => hst q (mem q (by rwa [pads_vec_deref_val] at hq)).1 (mem q (by rwa [pads_vec_deref_val] at hq)).2)
    values hc (fun q hq => hu _ (mem q (by rwa [pads_vec_deref_val] at hq)).1 (mem q (by rwa [pads_vec_deref_val] at hq)).2)
    values 0#usize (by simp) rfl hg (fun k _ => by simp)) ?_
  rintro v ⟨v1, v2, v3⟩
  refine ⟨v1, v2, fun k hk => ?_⟩
  rw [v3 k hk]
  congr 1
  have el : (alloc.vec.Vec.deref os).val.map (·.val) = othersUpTo r.start.val (r.end.val - r.start.val) x.place.val := by
    rw [pads_vec_deref_val, hos]
  rw [el, show (alloc.vec.Vec.deref os).val.length = (othersUpTo r.start.val (r.end.val - r.start.val) x.place.val).length by
    rw [← el, List.length_map]]
  rw [pad_others x.place.val r.start.val (r.end.val - r.start.val) _ _ ⟨by omega, by omega⟩]
  simp only [sidePlaces, h1, h2]
  congr 2; omega
end Refine.MoulinMajorityFull
