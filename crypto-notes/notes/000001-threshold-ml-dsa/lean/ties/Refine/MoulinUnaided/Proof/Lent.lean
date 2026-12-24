import Refine.MoulinUnaided.Statement.Lent
import Refine.MoulinUnaided.Proof.BatchCode
import Refine.MoulinUnaided.Proof.Engine.Crs
import Refine.MoulinUnaided.Proof.Program.Placement
/-! # src/prepare.rs -/
namespace Refine.MoulinUnaided.Wire
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc
open moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare
variable [X : Ext]

theorem quorum_spec (w : Wide) {d C g G} (hd : ComIs d C) (hg : GroupIs g G) (v : Slice U8) :
    prepare.quorum d g v ⦃ b => b = true ↔ C.Quorum (nats v.val) ∧ G.committee = C.hash calls ⦄ := by
  unfold prepare.quorum
  refine spec_bind (com_quorum w hd v) fun b hb => either (fun c => ?_) fun c => (spec_ok _).2 ⟨nofun, fun h => absurd (hb.2 h.1) c⟩
  refine spec_bind (com_numbers w hd).2.2.2.2.1 fun a ha => ?_
  rw [array_eq]
  refine (spec_ok _).2 ?_
  rw [decide_eq_true_eq, and_iff_right (hb.1 c), ← hg.1, ← ha, bytes_inj]
  exact ⟨congrArg _, fun e => (Array.eq_iff _ _).2 e⟩
theorem quorum_within {C : Com} {S} (h : C.Valid) (q : C.Quorum S) : ∀ i ∈ S, 1 ≤ i ∧ i ≤ 128 := fun i hi => by
  have := q.2.2 i hi; have := h.2.2.2.1; omega
theorem lends : Lends := by
  intro w c hc few After
  have go {k pl} (h : Prog.PlacementIs k pl) (placed : Met.Placed pl k) seed (v : Slice U8) (in' : ∀ i ∈ nats v.val, 1 ≤ i ∧ i ≤ 128)
      (len : v.val.length ≤ 128) : crs.Crs.expand_for c seed v pl.layout ⦃ c => After k (seed.map (bytes ·.val)) (nats v.val) c ⦄ := by
    unfold Wide at w
    refine spec_mono (((Engine.strings calls rfl).2 c hc).2.2 seed v _ _ (by simpa [nats] using in') rfl (h.layout.cts_eq ▸ h.layout.small.1.trans (by norm_num))
      (by omega)) fun c' ⟨h1, h2⟩ => ⟨h1, pl, placed, ?_⟩
    have := holds_spec' w c' seed v pl.layout ⟨0, 0, [], _, [], []⟩ rfl
    rw [h2] at this; exact ((spec_ok _).1 this).1 rfl
  refine ⟨fun d C hd h0 => ?_, fun d C g G v hd hg => ⟨?_, fun a => ?_⟩⟩
  · have ok := hd.2
    unfold prepare_keygen
    refine spec_bind (com_numbers w hd).1 fun t ht => spec_bind (com_key_params w hd h0 ht) ?_
    rintro _ ⟨p, rfl, -, key⟩
    obtain ⟨pl, e, h⟩ := spec_imp_exists Prog.placement_keygen
    simp only [asks, bind_tc_ok, key, e, placement.Placement.impl.layout]
    refine spec_bind (com_numbers w hd).2.2.2.2.2.1 fun v hv => ?_
    have hv : nats (alloc.vec.Vec.deref v).val = C.indices := by simpa using hv
    have n := congrArg List.length hv
    exact spec_bind (go h e none _ (fun i hi => by have := List.mem_range'_1.1 (hv ▸ hi :); have := ok.2.2.2.1; omega)
      (by have := ok.2.2.2.1; simp [Com.indices] at n ⊢; omega)) fun c' h => (spec_ok _).2 ⟨rfl, hv ▸ h⟩
  · unfold prepare_reshare
    refine spec_bind (quorum_spec w hd hg v) fun b hb => ?_
    obtain ⟨pl, e, h⟩ := spec_imp_exists Prog.placement_reshare
    simp only [check_eq, check, bind_tc_ok, hb]
    split_ifs with r <;> simp only [asks, bind_tc_ok, e, placement.Placement.impl.layout]
    · exact spec_bind (go h e _ v (quorum_within hd.2 r.1) (by simpa using quorum_few hd.2 r.1)) fun c' h => (spec_ok _).2 (hg.2.2.1 ▸ h)
    · exact (spec_ok _).2 rfl
  · unfold prepare_batch
    refine spec_bind (quorum_spec w hd hg v) fun b hb => spec_bind (Pₘ := fun t : Bool => t = true ↔ (C.Quorum (nats v.val) ∧
      G.committee = C.hash calls) ∧ 0 < a.val ∧ a.val ≤ 32 ∧ a.val % 4 = 0) ?_ fun t ht => ?_
    · split
      · simp only [Std.lift, bind_tc_ok]
        exact spec_mono (batch_size_spec _) fun _ h => by rw [h, and_iff_right (hb.1 ‹_›)]; simp
      · exact (spec_ok _).2 ⟨nofun, fun h => absurd (hb.2 h.1) ‹_›⟩
    simp only [check_eq, check, bind_tc_ok, ht]
    split_ifs with r <;> simp only [asks, bind_tc_ok, Std.lift]
    swap
    · exact (spec_ok _).2 rfl
    have four : (UScalar.cast .Usize a).val = 4 * (a.val / 4) := by have := r.2; simp; omega
    obtain ⟨pl, e, h⟩ := spec_imp_exists (Prog.placement_batch (by omega) (by omega) four)
    simp only [e, bind_tc_ok, placement.Placement.impl.layout]
    exact spec_bind (go h ⟨by omega, by omega, _, four, e⟩ _ v (quorum_within hd.2 r.1.1) (by simpa using quorum_few hd.2 r.1.1)) fun c' h => (spec_ok _).2 (hg.2.2.1 ▸ h)
end Refine.MoulinUnaided.Wire
