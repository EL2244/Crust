import Refine.ChainRelay.Abs
import Refine.ChainRelay.Proof.Rising
import Refine.ChainRelay.Proof.Wire
import Refine.Maps.All
import Rust.Std.Spec
/-! Lemmas on times, counters and the small helpers of core.rs. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

instance : PCmp chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration := ⟨time_partial_cmp⟩

@[step] theorem remove_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove A v i ⦃ r => r.1 = v.val[i.val] ∧ r.2.val = v.val.eraseIdx i.val ⦄ := by
  simp [alloc.vec.Vec.remove, List.getElem?_eq_getElem h]

@[step] theorem time_max_spec (a b : core.time.Duration) :
    core.cmp.Ord.max.trait_default chain_relay.core.time.Duration.Insts.CoreCmpOrd a b ⦃ r =>
      r.nanos = max a.nanos b.nanos ⦄ :=
  spec_mono (max_default_spec _ (fun x y => lt_default chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration x y) a b) fun r hr => by
    rw [hr]; simp only [key_time]; split <;> omega
@[step] theorem time_min_spec (a b : core.time.Duration) :
    core.cmp.Ord.min.trait_default chain_relay.core.time.Duration.Insts.CoreCmpOrd a b ⦃ r =>
      r.nanos = min a.nanos b.nanos ⦄ :=
  spec_mono (min_default_spec _ (fun x y => lt_default chain_relay.core.time.Duration.Insts.CoreCmpPartialOrdDuration x y) a b) fun r hr => by
    rw [hr]; simp only [key_time]; split <;> omega
theorem after_eq (t d : ℕ) : min (t + d) core.time.Duration.most = Spec.after t d := rfl
@[step] theorem slack_spec : core.SLACK ⦃ r => r.nanos = Spec.slack ⦄ := by
  unfold core.SLACK; step; simp_all [Spec.slack]
theorem sat_u64 (a b : U64) : (core.num.U64.saturating_add a b).val = Spec.plus a.val b.val := by
  show (BitVec.ofNat _ _).toNat = _
  have : UScalar.max .U64 = 2 ^ 64 - 1 := by scalar_tac
  rw [BitVec.toNat_ofNat, this, Spec.plus, top_eq]
  show _ % 2 ^ 64 = _
  omega
theorem sat_usize (hw : System.Platform.numBits = 64) (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = Spec.plus a.val b.val := by
  show (BitVec.ofNat _ _).toNat = _
  have := usize_max hw
  have : UScalar.max .Usize = 2 ^ 64 - 1 := by scalar_tac
  have e : UScalarTy.Usize.numBits = 64 := hw
  rw [BitVec.toNat_ofNat, this, Spec.plus, top_eq, e]
  omega
@[step] theorem bump_spec (c : U64) : core.bump c ⦃ r => r.val = Spec.plus c.val 1 ⦄ := by
  simp [core.bump, sat_u64]
@[step] theorem same_spec (a b : Slice U8) : core.same a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  simp [core.same, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, slice_eq]
theorem same_eq (a b : Slice U8) : core.same a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (same_spec a b); exact e

theorem toKind_inj {a b : wire.Kind} : toKind a = toKind b ↔ a = b := by cases a <;> cases b <;> simp [toKind]
theorem toSlot_inj {a b : wire.Slot} : toSlot a = toSlot b ↔ a = b := by
  cases a; cases b; simp [toSlot, toKind_inj]; intro _; exact ⟨UScalar.eq_of_val_eq, fun h => by rw [h]⟩
theorem kind_eq (a b : wire.Kind) : wire.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (toKind a = toKind b)) := by
  cases a <;> cases b <;> simp [wire.Kind.Insts.CoreCmpPartialEqKind.eq, toKind, read_discriminant, wire.Kind.read_discriminant]
theorem slot_eq (a b : wire.Slot) : wire.Slot.Insts.CoreCmpPartialEqSlot.eq a b = ok (decide (toSlot a = toSlot b)) := by
  unfold wire.Slot.Insts.CoreCmpPartialEqSlot.eq
  split
  · simp [kind_eq, toSlot, *]
  · rename_i h; simp [toSlot]; exact fun e => (h (UScalar.eq_of_val_eq e)).elim
theorem covers_eq (a b : wire.Slot) : wire.Slot.covers a b = ok ((toSlot a).covers (toSlot b)) := by
  unfold wire.Slot.covers Spec.Slot.covers
  rw [slot_eq, bind_tc_ok]
  by_cases h : toSlot a = toSlot b
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, kind_eq, bind_tc_ok, false_or]
    by_cases k : toKind a.kind = .finalize <;> simp [toKind, toSlot] <;> simp_all [toKind]
theorem below_eq (a b : wire.Slot) : wire.Slot.below a b = ok ((toSlot a).below (toSlot b)) := by
  obtain ⟨v, k⟩ := a
  obtain ⟨w, l⟩ := b
  have rank : ∀ k : wire.Kind, (IScalar.hcast .U8 (read_discriminant k : Isize)).val = (toKind k).rank := fun k => by
    cases k <;> simp [read_discriminant, wire.Kind.read_discriminant, toKind, Spec.Kind.rank, IScalar.hcast_val_eq]
  unfold wire.Slot.below Spec.Slot.below
  by_cases h : v.val < w.val
  · simp [h, toSlot]
  · by_cases e : v = w
    · subst e; simp [toSlot, lift, rank]
    · have : v.val ≠ w.val := fun x => e (UScalar.eq_of_val_eq x)
      simp [h, e, this, toSlot]
theorem contains_slot (s : Slice wire.Slot) (x : wire.Slot) :
    core.slice.Slice.contains wire.Slot.Insts.CoreCmpPartialEqSlot s x = ok (decide (toSlot x ∈ s.val.map toSlot)) := by
  classical
  rw [contains_eq _ (fun x y => (slot_eq x y).trans (by simp [toSlot_inj]))]
  simp [toSlot_inj]
theorem contains_peer (s : Slice U32) (x : U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 s x = ok (decide (x.val ∈ nats s.val)) := by
  rw [contains_eq core.cmp.PartialEqU32 (fun x y => by simp [core.cmp.impls.PartialEqU32.eq])]
  simp only [nats, List.mem_map, ok.injEq, decide_eq_decide]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => UScalar.eq_of_val_eq e ▸ h⟩
@[step] theorem add_spec (set : alloc.vec.Vec U32) (p : U32) (hw : System.Platform.numBits = 64)
    (h : (nats set.val).Nodup) : core.add set p ⦃ r =>
      r.1 = decide (p.val ∉ nats set.val) ∧ nats r.2.val = Spec.add (nats set.val) p.val ⦄ := by
  unfold core.add
  simp only [contains_peer, bind_tc_ok, deref_val, Spec.add]
  by_cases hp : p.val ∈ nats set.val
  · simp [hp]
  · have : set.val.length ≤ 2 ^ 32 := by
      have := (List.subperm_of_subset h (l₂ := List.range (2 ^ 32)) fun x hx => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
        exact List.mem_range.2 y.hBounds).length_le
      simpa [nats] using this
    have := usize_max hw
    simp only [hp, decide_false, Bool.false_eq_true, if_false]
    step as ⟨v, hv⟩
    simp [hv, nats]
theorem swap_insertIdx {T : Type} (l : List T) (x : T) (n : ℕ) (h : n < l.length) {h1 h2} :
    ((l.insertIdx (n + 1) x).set n ((l.insertIdx (n + 1) x)[n + 1]'h1)).set (n + 1) ((l.insertIdx (n + 1) x)[n]'h2) =
      l.insertIdx n x := by
  induction n generalizing l with
  | zero => cases l with
    | nil => simp at h
    | cons a l => simp
  | succ n ih => cases l with
    | nil => simp at h
    | cons a l =>
      simp only [List.insertIdx_succ_cons, List.set_cons_succ, List.getElem_cons_succ, List.cons.injEq, true_and]
      exact ih l (by simpa using h)
@[step] theorem put_spec {T : Type} (l : alloc.vec.Vec T) (i : Usize) (x : T) (hi : i.val ≤ l.val.length)
    (h : l.val.length < Usize.max) : core.put l i x ⦃ r => r.val = l.val.insertIdx i.val x ⦄ := by
  unfold core.put
  step as ⟨v, hv⟩
  unfold core.put_loop
  refine loop.spec_decr_nat (fun y => y.2.val) (fun y => i.val ≤ y.2.val ∧ y.2.val ≤ l.val.length ∧
    y.1.val = l.val.insertIdx y.2.val x) _ _ _ ?_ ⟨by simpa, by simp, by simp [hv]⟩
  rintro ⟨w, j⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [core.put_loop.body]
  split
  · rename_i hj
    have hj : i.val < j.val := hj
    have hl : w.val.length = l.val.length + 1 := by rw [h3, List.length_insertIdx_of_le_length h2]
    have hs : w.slice.val = w.val := rfl
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, core.slice.Slice.swap, bind_assoc]
    step as ⟨k, hk⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    step as ⟨k', hk'⟩
    refine ⟨by omega, by omega, ?_, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, j.val = n + 1 := ⟨j.val - 1, by omega⟩
    have hk : k.val = n := by omega
    have hk' : k'.val = n := by omega
    show s2.val = _
    simp only [hs2, hs1, Slice.set_val_eq, ha, hb, hs, h3, hk, hk', hn]
    exact swap_insertIdx _ _ _ (by omega)
  · rename_i hj
    have : j.val = i.val := by have : ¬ i.val < j.val := hj; omega
    simp [h3, this]
@[step] theorem add_slot_spec (l : alloc.vec.Vec wire.Slot) (x : wire.Slot) (h : l.val.length < Usize.max) :
    core.add_slot l x ⦃ r => r.val.map toSlot = Spec.addSlot (l.val.map toSlot) (toSlot x) ⦄ := by
  unfold core.add_slot Spec.addSlot
  simp only [contains_slot, bind_tc_ok, deref_val, iter_eq]
  by_cases hx : toSlot x ∈ l.val.map toSlot
  · simp [hx]
  · simp only [hx, decide_false, Bool.false_eq_true, if_false]
    step with position_spec _ _ (fun y => (toSlot x).below (toSlot y)) as ⟨o, it, ho⟩
    · intro y _; simp [core.add_slot.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut, below_eq]
    have hat := unwrap_findIdx l _ o (by simpa using ho)
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    · rw [hat]; exact List.findIdx_le_length
    rw [hv, hat, Spec.insertBy, List.map_insertIdx, List.findIdx_map]; rfl
@[step] theorem ones_spec (b : Slice Bool) : core.ones b ⦃ r => r.val = b.val.count true ⦄ := by
  unfold core.ones
  simp only [iter_eq, filter_eq, bind_tc_ok]
  refine spec_mono (count_spec _ _ id b fun x _ => rfl) fun r hr => ?_
  rw [hr, List.count]; congr 1; funext x; cases x <;> rfl
@[step] theorem cost_spec (count parts : Usize) (hw : System.Platform.numBits = 64) (h : 1 ≤ parts.val)
    (h' : parts.val ≤ 2 ^ 17) : core.cost count parts ⦃ r => r.val = Spec.cost count.val parts.val ∧ r.val ≤ 1024 ⦄ := by
  have := usize_max hw
  unfold core.cost core.WHOLE
  step with core.cmp.Ord.min.trait_default_Usize.spec as ⟨i, hi⟩
  have hi' : i.val = min count.val parts.val := by rw [hi]; simp
  step as ⟨w, hw'⟩
  have : w.val = 1024 := by rw [hw']; simp [Usize.size, Usize.numBits, hw]
  have : i.val * w.val ≤ 2 ^ 17 * 1024 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hy, hx, hi', ‹w.val = 1024›]
  refine ⟨rfl, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)⟩
  have : min count.val parts.val ≤ parts.val := min_le_right ..
  omega
theorem bytes_be (k x : ℕ) : bytes (Spec.be k x) = (le k x).reverse := by
  simp only [Spec.be, le, bytes, List.map_map, List.map_reverse]
  congr 1
theorem number_eq (l : List U8) : number (bytes l.reverse) = Spec.number l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, bytes_cons, number_cons, ih]
    simp [Spec.number, List.foldl_append, Nat.add_comm]
theorem part_label : core.PART.val = Spec.ascii "certificate-relay/part" := by unfold core.PART; decide +kernel
theorem list_label : core.LIST.val = Spec.ascii "certificate-relay/list" := by unfold core.LIST; decide +kernel
theorem order_label : core.ORDER.val = Spec.ascii "certificate-relay/order" := by unfold core.ORDER; decide +kernel
theorem draw_label : core.DRAW.val = Spec.ascii "certificate-relay/draw" := by unfold core.DRAW; decide +kernel
theorem print_label : core.FINGERPRINT.val = Spec.ascii "certificate-relay/fingerprint" := by
  unfold core.FINGERPRINT; decide +kernel
theorem be8 (x : U64) : (core.num.U64.to_be_bytes x).val = Spec.be 8 x.val := by
  apply bytes_injective
  have := u64_to_le x
  rw [bytes_be, ← this]
  simp [core.num.U64.to_le_bytes, core.num.U64.to_be_bytes, BitVec.toBEBytes, bytes]
theorem be4 (x : U32) : (core.num.U32.to_be_bytes x).val = Spec.be 4 x.val := by
  apply bytes_injective
  have := u32_to_le x
  rw [bytes_be, ← this]
  simp [core.num.U32.to_le_bytes, core.num.U32.to_be_bytes, BitVec.toBEBytes, bytes]
theorem from_be8 (a : Array U8 8#usize) : (core.num.U64.from_be_bytes a).val = Spec.number a.val := by
  rw [← number_eq, ← fromLE_toNat]
  show (core.num.U64.from_be_bytes a).bv.toNat = _
  simp only [core.num.U64.from_be_bytes, BitVec.fromBEBytes, U64.bv, BitVec.toNat_cast]
  rw [List.map_reverse]
theorem from_be4 (a : Array U8 4#usize) : (core.num.U32.from_be_bytes a).val = Spec.number a.val := by
  rw [← number_eq, ← fromLE_toNat]
  show (core.num.U32.from_be_bytes a).bv.toNat = _
  simp only [core.num.U32.from_be_bytes, BitVec.fromBEBytes, U32.bv, BitVec.toNat_cast]
  rw [List.map_reverse]
section
variable {H : Type} {HI : ext.Hash H} {C : Spec.Conf}
theorem part_digest_spec (h : Hashes HI C.hash C.size) (p : Slice U8) :
    core.part_digest HI p ⦃ d => d.val = C.partDigest p.val ⦄ := by
  unfold core.part_digest
  simp only [lift, bind_tc_ok]
  refine spec_mono (h.of _) fun d hd => ?_
  rw [hd, Spec.Conf.partDigest, ← part_label]; simp [Array.make]
theorem message_digest_spec (h : Hashes HI C.hash C.size) (m : Slice U8) :
    core.message_digest HI m ⦃ d => d.val = C.hash m.val ⦄ := by
  unfold core.message_digest
  simp only [lift, bind_tc_ok]
  refine spec_mono (h.of _) fun d hd => ?_
  rw [hd]; simp [Array.make]
theorem list_digest_spec (h : Hashes HI C.hash C.size) (subject frame all : Slice U8) (ds : List Spec.Bytes)
    (e : all.val = ds.flatten) :
    core.list_digest HI subject frame all ⦃ d => d.val = C.hash (Spec.listInput subject.val frame.val ds) ⦄ := by
  unfold core.list_digest
  simp only [lift, bind_tc_ok]
  refine spec_mono (h.of _) fun d hd => ?_
  rw [hd, Spec.listInput, ← list_label, ← e]; simp [Array.make, be8]
theorem order_toss_spec (h : Hashes HI C.hash C.size) (secret : U64) (p : U32) : core.order_toss HI secret p ⦃ d =>
    d.val = C.hash (Spec.ascii "certificate-relay/order" ++ Spec.be 8 secret.val ++ Spec.be 4 p.val) ⦄ := by
  unfold core.order_toss
  simp only [lift, bind_tc_ok]
  refine spec_mono (h.of _) fun d hd => ?_
  rw [hd, ← order_label]; simp [Array.make, be8, be4]
theorem fingerprint_spec (h : Hashes HI C.hash C.size) (f : C.Fits) (salt d : Slice U8) :
    core.fingerprint HI salt d ⦃ r => r.val = C.print salt.val d.val ⦄ := by
  unfold core.fingerprint
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (h.of _) fun v hv => ?_
  have hl : v.val.length = C.size := by rw [hv, f.hash]
  have := f.size.1
  have hp : wire.PRINT.val = 8 := by simp [wire.PRINT]
  step as ⟨s2, h2, h2'⟩
  step as ⟨s3, h3⟩
  rw [Spec.Conf.print, ← print_label, h3]
  simp [Array.make] at hv
  have : s2.val.length = 8 := by simpa [hp] using h2'
  simp [Array.from_slice, h2, hp, hv, f.hash, show 8 ≤ C.size by omega]
end

@[step] theorem peer_new_spec (hw : System.Platform.numBits = 64) (C : Spec.Conf) :
    core.PeerState.new ⦃ y => toPeer C y = {} ⦄ := by
  have := usize_max hw
  unfold core.PeerState.new
  step as ⟨d, hd⟩
  simp [toPeer, top_eq, core.num.Usize.MAX, core.num.U64.MAX, this, U64.rMax, hd]
@[step] theorem want_new_spec (x : wire.Slot) : core.Want.new x ⦃ y => toWant y = { slot := toSlot x } ⦄ := by
  unfold core.Want.new
  step as ⟨d, hd⟩
  simp [toWant, hd, nats]
theorem voted_spec (C : Spec.Conf) (y : core.PeerState) (subject : Slice U8) :
    core.PeerState.voted y subject ⦃ r => r.map (·.val) = (toPeer C y).voted subject.val ⦄ := by
  unfold core.PeerState.voted
  simp only [iter_eq, bind_tc_ok]
  step with position_spec _ _ (fun v : core.Vote => decide (v.subject.val = subject.val)) as ⟨o, it, ho⟩
  · intro y _; simp [core.PeerState.voted.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut, same_eq]
  rw [ho, deref_val, Spec.Peer.voted, toPeer, List.findIdx?_map]
  congr 1
/-! ## The relay -/
section
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}

theorem Rep.peers (h : Rep LI HI C r s) : s.peers = r.peers.val.map (toPeer C) := by rw [← h.state]; rfl
theorem Rep.wants (h : Rep LI HI C r s) : s.wants = r.wants.val.map toWant := by rw [← h.state]; rfl
theorem Rep.waiting (h : Rep LI HI C r s) : s.waiting = r.waiting.val.map toWaiting := by rw [← h.state]; rfl
theorem Rep.kept (h : Rep LI HI C r s) : s.kept = r.kept.val.map toKept := by rw [← h.state]; rfl
theorem Rep.actions (h : Rep LI HI C r s) : s.actions = r.actions.val.map toAction := by rw [← h.state]; rfl
theorem Rep.peer (h : Rep LI HI C r s) {i : ℕ} (hi : i < r.peers.val.length) : s.peer i = toPeer C r.peers.val[i] := by
  simp [Spec.State.peer, h.peers, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
theorem Rep.want (h : Rep LI HI C r s) {i : ℕ} (hi : i < r.wants.val.length) : s.want i = toWant r.wants.val[i] := by
  simp [Spec.State.want, h.wants, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
theorem Rep.ask (h : Rep LI HI C r s) {i : ℕ} (hi : i < r.waiting.val.length) : s.ask i = toWaiting r.waiting.val[i] := by
  simp [Spec.State.ask, h.waiting, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
theorem toWant_offer (x : core.Want) {k : ℕ} (hk : k < x.offers.val.length) : (toWant x).offer k = toOffer x.offers.val[k] := by
  simp [Spec.Want.offer, toWant, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
/-- A write at place i, read through g, is a change of the item at i. -/
theorem map_set {α β : Type} (g : α → β) (l : List α) {i : ℕ} (hi : i < l.length) (x : α) (f : β → β)
    (e : g x = f (g l[i])) : (l.set i x).map g = (l.map g).modify i f := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  by_cases hj : i = j
  · subst hj; simp [e]
  · simp [hj]
/-- The relay with the state of peer i written anew. -/
theorem Rep.onPeer (h : Rep LI HI C r s) {i : ℕ} (hi : i < r.peers.val.length) {v : alloc.vec.Vec core.PeerState}
    {y : core.PeerState} (hv : v.val = r.peers.val.set i y) (f : Spec.Peer → Spec.Peer) (e : toPeer C y = f (s.peer i)) :
    Rep LI HI C { r with peers := v } (s.onPeer i f) := by
  refine ⟨h.fixed, ?_⟩
  rw [h.peer hi] at e
  rw [← h.state]; simp only [toState, Spec.State.onPeer, hv, map_set _ _ hi y f e]
/-- The relay with the wanted slot w written anew. -/
theorem Rep.onWant (h : Rep LI HI C r s) {w : ℕ} (hw : w < r.wants.val.length) {v : alloc.vec.Vec core.Want}
    {y : core.Want} (hv : v.val = r.wants.val.set w y) (f : Spec.Want → Spec.Want) (e : toWant y = f (s.want w)) :
    Rep LI HI C { r with wants := v } (s.onWant w f) := by
  refine ⟨h.fixed, ?_⟩
  rw [h.want hw] at e
  rw [← h.state]; simp only [toState, Spec.State.onWant, hv, map_set _ _ hw y f e]

theorem faults_spec (h : Rep LI HI C r s) : core.Relay.faults LI HI r ⦃ x => x.val = C.faults ⦄ := by
  have := h.fixed.fits.n.1
  have := h.fixed.n
  unfold core.Relay.faults
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi, Spec.Conf.faults, this]
theorem share_spec (h : Rep LI HI C r s) : core.Relay.share LI HI r ⦃ x => x.map (·.val) = C.share ⦄ := by
  have e : C.share = _ := congrArg Spec.Settings.share h.fixed.settings
  unfold core.Relay.share
  rw [e, toSettings]
  cases r.settings.share <;> simp [core.num.nonzero.NonZero.get, lift,
    U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner]
theorem width_spec (h : Rep LI HI C r s) : core.Relay.width LI HI r ⦃ x => x.val = C.share.getD Spec.top ⦄ := by
  have e : C.share = _ := congrArg Spec.Settings.share h.fixed.settings
  have := usize_max h.fixed.words
  unfold core.Relay.width
  rw [e, toSettings]
  cases r.settings.share <;> simp [core.num.nonzero.NonZero.get, core.num.Usize.MAX, this, top_eq,
    U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner]
theorem Rep.share_lt (h : Rep LI HI C r s) : ∀ x ∈ C.share, 1 ≤ x ∧ x < 2 ^ 32 := by
  have e : C.share = _ := congrArg Spec.Settings.share h.fixed.settings
  intro x hx
  rw [e, toSettings] at hx
  obtain ⟨y, _, rfl⟩ := Option.mem_map.1 hx
  exact ⟨Nat.one_le_iff_ne_zero.2 y.property, y.val.hBounds⟩
theorem holds_spec (h : Rep LI HI C r s) (x : wire.Slot) : core.Relay.holds LI HI r x ⦃ b => b = s.holds (toSlot x) ⦄ := by
  unfold core.Relay.holds Spec.State.holds
  have : (core.option.Option.unwrap_or r.finalized 0#u64).val = s.finalized.getD 0 := by
    rw [← h.state, toState]; cases r.finalized <;> simp [core.option.Option.unwrap_or]
  simp only [lift, bind_tc_ok, contains_slot, ← this]
  rw [← h.state]
  split <;> simp_all [toState, toSlot]
/-- The search by halving ends at a place below which all slots are lower, and at which the slot is not. -/
theorem place_found (h : Rep LI HI C r s) (up : Spec.Rising s) (x : wire.Slot) : core.Relay.place LI HI r x ⦃ w =>
    w.val ≤ s.wants.length ∧
    s.wanted (toSlot x) = (if w.val < s.wants.length ∧ (s.want w.val).slot = toSlot x then some w.val else none) ∧
    (s.wanted (toSlot x) = none → s.wants.findIdx ((toSlot x).below ·.slot) = w.val) ⦄ := by
  have hl : s.wants.length = r.wants.val.length := by simp [h.wants]
  have hs : ∀ i (hi : i < s.wants.length), s.wants[i].slot = toSlot (r.wants.val[i]'(hl ▸ hi)).slot := fun i hi => by
    simp [h.wants, toWant]
  have rise : ∀ i j (hi : i < s.wants.length) (hj : j < s.wants.length), i < j → s.wants[i].slot.below s.wants[j].slot :=
    fun i j hi hj c => List.pairwise_iff_getElem.1 (List.pairwise_map.1 up) i j hi hj c
  unfold core.Relay.place core.Relay.place_loop
  refine loop.spec_decr_nat (fun y => y.2.val - y.1.val) (fun y => y.1.val ≤ y.2.val ∧ y.2.val ≤ s.wants.length ∧
    (∀ i (hi : i < s.wants.length), i < y.1.val → s.wants[i].slot.below (toSlot x)) ∧
    ∀ hi : y.2.val < s.wants.length, ¬s.wants[y.2.val].slot.below (toSlot x)) _ _ _ ?_
    ⟨by simp, by simp [hl], by simp, by simp [hl]⟩
  rintro ⟨low, high⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [core.Relay.place_loop.body]
  split
  · rename_i c
    have c : low.val < high.val := c
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    have hm' : m.val < s.wants.length := by omega
    step as ⟨y, hy⟩
    rw [below_eq, bind_tc_ok, hy, ← hs m.val hm']
    split
    · rename_i d
      step as ⟨n, hn⟩
      refine ⟨by omega, h2, fun i hi e => ?_, h4, by omega⟩
      rcases Nat.lt_or_eq_of_le (show i ≤ m.val by omega) with g | rfl
      · exact Spec.lower_trans (rise i m.val hi hm' g) d
      · exact d
    · rename_i d
      exact (spec_ok _).2 ⟨show low.val ≤ m.val by omega, hm'.le, h3, fun _ => d,
        show m.val - low.val < high.val - low.val by omega⟩
  · rename_i c
    have e : low.val = high.val := by have : ¬low.val < high.val := c; omega
    exact (spec_ok _).2 ⟨by omega, up.found (toSlot x) (by omega) h3 (by simpa only [e] using h4)⟩
theorem place_spec (h : Rep LI HI C r s) (up : Spec.Rising s) (x : wire.Slot) (hx : s.wanted (toSlot x) = none) :
    core.Relay.place LI HI r x ⦃ w => w.val = s.wants.findIdx ((toSlot x).below ·.slot) ⦄ :=
  spec_mono (place_found h up x) fun _ hw => (hw.2.2 hx).symm
theorem wanted_spec (h : Rep LI HI C r s) (up : Spec.Rising s) (x : wire.Slot) :
    core.Relay.wanted LI HI r x ⦃ o => o.map (·.val) = s.wanted (toSlot x) ⦄ := by
  have hl : s.wants.length = r.wants.val.length := by simp [h.wants]
  unfold core.Relay.wanted
  refine spec_bind (place_found h up x) fun w ⟨_, hw, _⟩ => ?_
  rw [hw]
  dsimp only
  by_cases c : w.val < r.wants.val.length
  · rw [if_pos (show w < r.wants.len by simpa using c)]
    simp only [bind_assoc]
    step as ⟨y, hy⟩
    rw [slot_eq, bind_tc_ok, h.want c, hl, hy]
    by_cases d : toSlot r.wants.val[w.val].slot = toSlot x <;> simp [core.bool.Bool.then_some, c, d, toWant]
  · rw [if_neg (show ¬w < r.wants.len by simpa using c)]
    simp [core.bool.Bool.then_some, hl, c]
theorem admit_spec (h : Rep LI HI C r s) (p : U32) : core.Relay.admit LI HI r p ⦃ x => Rep LI HI C x (s.admit p.val) ⦄ := by
  have := usize_max h.fixed.words
  have := p.hBounds
  unfold core.Relay.admit core.Relay.admit_loop
  refine spec_bind (loop.spec_decr_nat (fun y => p.val + 1 - y.peers.val.length)
    (fun y => ∃ v k, y = { r with peers := v } ∧ v.val.map (toPeer C) = s.peers ++ List.replicate k ({} : Spec.Peer) ∧
      k ≤ p.val + 1 - s.peers.length)
    (fun y => ∃ v : alloc.vec.Vec core.PeerState, y = (r.settings, r.layout, r.epoch, r.n, r.me, r.payload, r.seed,
      r.finalized, r.held, r.reached, r.owed, r.replay, r.kept, r.waiting, r.earned, r.free_at, r.cycle, r.outer,
      r.wants, v, r.step, r.turn, r.goals, r.actions, r.counts, r.hasher) ∧ v.val.map (toPeer C) = (s.admit p.val).peers) _ _ ?_
    ⟨r.peers, 0, rfl, by simp [h.peers], by omega⟩) ?_
  · rintro _ ⟨v, k, rfl, hv, hk⟩
    have hl : v.val.length = s.peers.length + k := by simpa using congrArg List.length hv
    simp only [core.Relay.admit_loop.body]
    step as ⟨i, hi⟩
    have hi : i.val = p.val := by simp [hi]
    split
    · rename_i c
      have c : v.val.length ≤ p.val := by simpa [hi] using c
      step with peer_new_spec h.fixed.words C as ⟨y, hy⟩
      step as ⟨w, hw⟩
      refine ⟨⟨w, k + 1, rfl, ?_, by omega⟩, by simp [hw]; omega⟩
      simp [hw, hv, hy, List.replicate_succ']
    · rename_i c
      have c : ¬ v.val.length ≤ p.val := by simpa [hi] using c
      exact (spec_ok _).2 ⟨v, rfl, by rw [hv, show k = p.val + 1 - s.peers.length by omega]; rfl⟩
  · rintro _ ⟨v, rfl, hv⟩
    refine (spec_ok _).2 ⟨h.fixed, ?_⟩
    rw [← h.state] at hv ⊢
    simp only [toState, hv, Spec.State.admit]
theorem mark_spec (h : Rep LI HI C r s) (p : U32) (hp : p.val < s.peers.length) (k : U64) :
    core.Relay.mark LI HI r p k ⦃ x => Rep LI HI C x (s.mark p.val k.val) ⦄ := by
  have hp : p.val < r.peers.val.length := by simpa [h.peers] using hp
  unfold core.Relay.mark
  step as ⟨i, hi⟩
  have hi : i.val = p.val := by simp [hi]
  step as ⟨y, back, hy, hb⟩
  refine h.onPeer hp (y := { y with failed := k }) (by simp [hb, hi]) _ ?_
  simp only [h.peer hp, hy, hi, toPeer]
theorem draw_spec (h : Rep LI HI C r s) : core.Relay.draw LI HI r ⦃ x =>
    (x.1.1.val, x.1.2.val) = Spec.draw C s.stepped ∧ Rep LI HI C x.2 s.stepped ⦄ := by
  have f := h.fixed.fits
  unfold core.Relay.draw
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (h.fixed.hash.of _) fun v hv => ?_
  have hl : v.val.length = C.size := by rw [hv, f.hash]
  have := f.size.1
  have hp : wire.SALT.val = 16 := by simp [wire.SALT]
  step as ⟨j, hj⟩
  step as ⟨s4, h4, h4'⟩
  step as ⟨s5, h5⟩
  step as ⟨s6, h6, h6'⟩
  step as ⟨b, hb⟩
  have hs : s.stepped.step = i.val := by rw [hi, ← h.state]; rfl
  refine ⟨?_, h.fixed, by rw [← h.state]; simp [toState, Spec.State.stepped, hi]⟩
  simp [Array.make, be8, draw_label] at hv
  have : s4.val.length = 8 := by simpa [hp, hj] using h4'
  simp [Spec.draw, hs, h.fixed.seed, ← hv, from_be8, hb, h6, h5, Array.from_slice, h4, hp, hj, List.slice,
    show 8 ≤ v.val.length - 16 by omega]
theorem refuse_spec (h : Rep LI HI C r s) (ha : s.actions.length < 2 ^ 63) (p : U32) (d : Slice U8)
    (hd : d.val.length ≤ 2 ^ 16) : core.Relay.refuse LI HI r p d ⦃ x => Rep LI HI C x (Spec.refuse s p.val d.val) ⦄ := by
  have := usize_max h.fixed.words
  have : r.actions.val.length = s.actions.length := by simp [h.actions]
  unfold core.Relay.refuse
  step with encode_spec h.fixed.words as ⟨b, hb⟩
  · simp [toMessage, Spec.Message.encode]; omega
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  refine ⟨h.fixed, ?_⟩
  rw [← h.state]
  simp [toState, Spec.refuse, Spec.State.emit, Spec.State.count, hv, hi, toAction, hb, toMessage, toCounts]
theorem drained_spec (h : Rep LI HI C r s) (now : core.time.Duration) :
    core.Relay.drained LI HI r now ⦃ x => Rep LI HI C x (Spec.drained C s now.nanos) ⦄ := by
  unfold core.Relay.drained Spec.drained
  simp only [iter_eq, bind_tc_ok]
  refine spec_bind (any_spec' _ _ (fun v : core.Waiting => decide (v.ready.nanos ≤ now.nanos ∧ v.peer.val < C.n)) _ ?_) ?_
  · intro y _
    simp only [core.Relay.drained.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut, le_default,
      bind_tc_ok, key_time, lift, h.fixed.n]
    by_cases c : y.ready.nanos ≤ now.nanos <;> simp [c]
  rintro ⟨b, it⟩ hb
  have : b = s.waiting.any fun x => x.ready ≤ now.nanos ∧ x.peer < C.n := by
    rw [show b = _ from hb, h.waiting, List.any_map, deref_val]; rfl
  rw [← this]
  cases b
  · show (core.bump r.cycle >>= _) ⦃ _ ⦄
    step as ⟨i, hi⟩
    exact ⟨h.fixed, by rw [← h.state]; simp [toState, hi]⟩
  · simpa using h
end

/-- The calls of the layout but shape give the values of the layout as the relay reads it. -/
structure Serves {L : Type} (I : layout.Layout L) (l : L) (n : Usize) (ly : Spec.Layout) : Prop where
  arrange : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.arrange l n b ⦃ r => Ordered b r (ly.arrange b.val) ⦄
  restore : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.restore l n b ⦃ r => Ordered b r (ly.restore b.val) ⦄
  frame : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.frame l n b ⦃ r => r.map (·.val) = ly.frame b.val ⦄
  part : ∀ b : Slice U8, b.val.length ≤ 2 ^ 50 → I.part l b ⦃ r => r.map (·.val) = ly.part b.val ⦄
theorem Fixed.serves {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C settings l epoch n me payload seed}
    (h : Fixed LI HI C settings l epoch n me payload seed) : Serves LI l n C.layout := by
  obtain ⟨ly, c, e⟩ := h.layout
  rw [e]
  exact ⟨c.arrange, c.restore, c.frame, c.part⟩
theorem other_spec {b b' : Slice U8} {c x} (h : Ordered b (some c) x) (e : b'.val = b.val) :
    core.other b' c ⦃ o => x = some (o.map (·.val)) ⦄ := by
  unfold core.other
  rcases c with y | y
  · have h : x = some (if y.val = b.val then none else some y.val) := h
    simp only [slice_eq]
    by_cases c : y.val = b.val <;> simp [h, c, e, to_vec_eq]
  · exact (spec_ok _).2 h
/-- A borrowed result gives its own bytes. -/
theorem Ordered.lent {b y : Slice U8} {x} (h : Ordered b (some (.Borrowed y)) x) :
    ∃ o, x = some o ∧ o.getD b.val = y.val := by
  refine ⟨_, h, ?_⟩
  split
  · rename_i c; exact c.symm
  · rfl
theorem longest_spec : core.LONGEST ⦃ r => r.val = 2 ^ 32 - 1 ⦄ := by
  have := @Rust.usize_big
  simp only [core.LONGEST, spec_ok, core.num.U32.MAX, U32.rMax]
  scalar_tac
theorem shape_spec {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C r s} (h : Rep LI HI C r s) (b : Slice U8)
    (hb : b.val.length ≤ 2 ^ 50) : core.Relay.shape LI HI r b ⦃ o => o.map toShape = C.layout.shape b.val ⦄ := by
  obtain ⟨ly, c, e⟩ := h.fixed.layout
  have big := @Rust.usize_big
  have hn : r.n.val ≤ 2 ^ 16 := h.fixed.n ▸ h.fixed.fits.n.2
  obtain ⟨most, e1, h1⟩ := spec_imp_exists (Usize.add_spec (x := r.n) (y := 1#usize) (by simp; omega))
  obtain ⟨longest, e2, h2⟩ := spec_imp_exists longest_spec
  unfold core.Relay.shape
  refine spec_bind (c.shape b hb) fun o ho => ?_
  rw [e, Spec.Layout.tested, e1, e2]
  dsimp only
  rw [← ho]
  rcases o with _ | sh
  · simp
  have e0 : (toShape sh).signers = [] ↔ sh.signers.val = [] := by simp [toShape, nats]
  have e3 : (toShape sh).signers.length ≤ r.n.val + 1 ↔ sh.signers.val.length ≤ most.val := by simp [toShape, nats, h1]
  have e4 : (toShape sh).part < 4294967296 ↔ sh.part.val ≤ longest.val := by simp [toShape, h2]; omega
  by_cases c0 : sh.signers.val = [] <;> by_cases c1 : sh.head.val ≤ b.val.length <;> by_cases c2 : sh.tail.val ≤ b.val.length <;>
    by_cases c3 : sh.signers.val.length ≤ most.val <;> by_cases c4 : sh.part.val ≤ longest.val <;>
    simp [alloc.vec.Vec.is_empty, core.bool.Bool.then_some, Option.filter, e0, e3, e4, c0, c1, c2, c3, c4,
      show (toShape sh).head = sh.head.val from rfl, show (toShape sh).tail = sh.tail.val from rfl]
theorem Spec.Layout.Sane.tested {ly : Spec.Layout} (h : ly.Sane) {n : ℕ}
    (hn : ∀ f, ∀ sh ∈ ly.shape f, sh.signers.length ≤ n + 1) : ly.tested n = ly := by
  have : (fun f => (ly.shape f).filter fun sh => sh.signers ≠ [] ∧ sh.head ≤ f.length ∧ sh.tail ≤ f.length ∧
      sh.signers.length ≤ n + 1 ∧ sh.part < 2 ^ 32) = ly.shape := by
    funext f
    cases e : ly.shape f with
    | none => rfl
    | some sh =>
      obtain ⟨a, -, g, b, c⟩ := h.shape f sh e
      rw [Option.filter, if_pos (decide_eq_true ⟨List.length_pos_iff.1 a, b, c, hn f sh e, g⟩)]
  rw [Spec.Layout.tested, this]
/-- Each shape that the relay takes fits, whatever the layout gives. -/
theorem Spec.Layout.tested_fits (ly : Spec.Layout) (n : ℕ) (f : Spec.Bytes) (sh : Spec.Shape) (hn : n ≤ 2 ^ 16)
    (e : (ly.tested n).shape f = some sh) : sh.Fits f ∧ sh.signers.length ≤ n + 1 := by
  simp only [Spec.Layout.tested, Option.filter_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨-, a, b, c, d, g⟩ := e
  exact ⟨⟨List.length_pos_iff.2 a, by omega, g, b, c⟩, d⟩

end Refine.ChainRelay
