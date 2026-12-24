import Refine.ChainRelay.Proof.Basic
import Refine.ChainRelay.Proof.RoundSpec
/-! Indexing and small arithmetic as equations, for the proofs on rounds. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {T : Type}

theorem idx (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e]
theorem idxm (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, e, bind_tc_ok]
theorem idx' (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val] := by
  rw [← alloc.vec.Vec.index_slice_index, idx v i h]
theorem idxm' (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i = ok (v.val[i.val], v.set i) := by rw [← alloc.vec.Vec.index_mut_slice_index, idxm v i h]
theorem sidx (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  exact e
theorem set_set (v : alloc.vec.Vec T) (i : Usize) (a b : T) : (v.set i a).set i b = v.set i b := by
  apply alloc.vec.Vec.ext; simp
theorem get_set (v : alloc.vec.Vec T) (i : Usize) (a : T) (h : i.val < (v.set i a).val.length) :
    (v.set i a).val[i.val] = a := by simp
theorem cast32 (p : U32) : (UScalar.cast .Usize p).val = p.val := by scalar_tac
theorem usub (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  show (BitVec.ofNat _ _).toNat = _
  have := a.hBounds
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
theorem umax (a b : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = max a.val b.val ⦄ :=
  spec_mono (core.cmp.Ord.max.trait_default_Usize.spec a b) fun r hr => by
    rw [hr, core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
theorem max64 (a b : U64) : core.cmp.Ord.max.trait_default core.cmp.OrdU64 a b ⦃ r => r.val = max a.val b.val ⦄ :=
  spec_mono (core.cmp.Ord.max.trait_default_U64.spec a b) fun r hr => by
    rw [hr, core.cmp.impls.OrdU64.max]; split <;> scalar_tac
theorem umin (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body,
    core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
  by_cases h : b.val < a.val <;> simp [h] <;> omega
theorem whole_spec : core.WHOLE ⦃ r => r.val = 1024 ⦄ := by
  unfold core.WHOLE
  step as ⟨x, hx⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  · rw [hx]; simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp [*]
theorem bit_val (b : Bool) : (core.convert.num.FromU64Bool.from b).val = b.toNat := by cases b <;> rfl
theorem time_gt (a b : core.time.Duration) : core.cmp.PartialOrd.gt.trait_default
    chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b = ok (decide (b.nanos < a.nanos)) := gt_default _ a b
theorem time_le (a b : core.time.Duration) : core.cmp.PartialOrd.le.trait_default
    chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b = ok (decide (a.nanos ≤ b.nanos)) := le_default _ a b
theorem time_lt (a b : core.time.Duration) : core.cmp.PartialOrd.lt.trait_default
    chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration a b = ok (decide (a.nanos < b.nanos)) := lt_default _ a b

section
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
theorem peers_len (h : Rep LI HI C r s) : s.peers.length = r.peers.val.length := by rw [h.peers]; simp
theorem wants_len (h : Rep LI HI C r s) : s.wants.length = r.wants.val.length := by rw [h.wants]; simp
theorem actions_len (h : Rep LI HI C r s) : s.actions.length = r.actions.val.length := by rw [h.actions]; simp
theorem step_eq (h : Rep LI HI C r s) : s.step = r.step.val := by rw [← h.state]; rfl
theorem keep_eq (h : Rep LI HI C r s) : C.keep = r.settings.keep.nanos := congrArg (·.keep) h.fixed.settings
theorem timeout_eq (h : Rep LI HI C r s) : C.timeout = r.settings.timeout.nanos := congrArg (·.timeout) h.fixed.settings
theorem votes_eq (h : Rep LI HI C r s) : C.votes = r.settings.votes.val := congrArg (·.votes) h.fixed.settings
theorem peer32 (h : Rep LI HI C r s) {p : U32} (hp : (UScalar.cast .Usize p).val < r.peers.val.length) :
    s.peer p.val = toPeer C r.peers.val[(UScalar.cast .Usize p).val] := by rw [← h.peer hp, cast32]
theorem onPeer32 (h : Rep LI HI C r s) {p : U32} (hp : (UScalar.cast .Usize p).val < r.peers.val.length)
    (y : core.PeerState) (f : Spec.Peer → Spec.Peer) (e : toPeer C y = f (s.peer p.val)) :
    Rep LI HI C { r with peers := r.peers.set (UScalar.cast .Usize p) y } (s.onPeer p.val f) := by
  rw [← cast32 p] at e ⊢
  exact h.onPeer hp (alloc.vec.Vec.set_val_eq ..) f e
theorem setWant (h : Rep LI HI C r s) {w : ℕ} {v : alloc.vec.Vec core.Want} {y : core.Want}
    (hv : v.val = r.wants.val.set w y) : Rep LI HI C { r with wants := v } { s with wants := s.wants.set w (toWant y) } := by
  refine ⟨h.fixed, ?_⟩
  rw [← h.state]; simp only [toState, hv, List.map_set]
end
theorem onOffer_eq (x : core.Want) {k : Usize} (hk : k.val < x.offers.val.length) (y : core.Offer)
    (f : Spec.Offer → Spec.Offer) (e : toOffer y = f (toOffer x.offers.val[k.val])) :
    (x.offers.set k y).val.map toOffer = ((toWant x).onOffer k.val f).offers := by
  rw [alloc.vec.Vec.set_val_eq, map_set _ _ hk y f e]; rfl

end Refine.ChainRelay.Round
