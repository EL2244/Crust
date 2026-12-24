import Refine.RimeEarned.Proof.Groups.Store
import Refine.RimeEarned.Proof.Groups.Deal.Shared
import Refine.RimeEarned.Statement.GroupsDealCalls
/-! # The link: Ask and Take -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Deal Signed
namespace Deal
theorem context_bytes : bytes groups.deal.CONTEXT.val = context := by unfold groups.deal.CONTEXT; rw [Array.val_to_slice]; decide
theorem context_len : groups.deal.CONTEXT.length < 256 := by unfold groups.deal.CONTEXT; simp
variable {d : Description} {did : Array U8 64#usize}
theorem asked_spec (C : Laws φ) (hd : bytes did.val = d.did) (i : Usize) (hi : i.val < 32) {ek : Slice U8} {y} (he : bytes ek.val = y)
    (hl : y.length ≤ 2 ^ 20) : groups.deal.asked did i ek ⦃ r => bytes r.val = d.asked φ i.val y ⦄ := by
  have := @usize_big
  have := length_of he
  unfold groups.deal.asked
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "ask" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0, Slice.length]; omega)) fun f3 ⟨h3, _⟩ => ?_
  refine spec_mono (public_spec C h3 _) fun r hr => ?_
  rw [hr, cast16 i (by omega), Array.val_to_slice, hd, he]; rfl
theorem signed_spec (C : Laws φ) (hd : bytes did.val = d.did) (i : Usize) (hi : i.val < 32) {ek b : Slice U8} {y z} (he : bytes ek.val = y)
    (hb : bytes b.val = z) (hl : y.length ≤ 2 ^ 20 ∧ z.length ≤ 2 ^ 20) : groups.deal.signed did i ek b ⦃ r => bytes r.val = d.signed φ i.val y z ⦄ := by
  have := @usize_big
  have := length_of he
  have := length_of hb
  unfold groups.deal.signed
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "parcel" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0, Slice.length]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by simp [l3, l2, l1, l0, Slice.length]; omega)) fun f4 ⟨h4, _⟩ => ?_
  refine spec_mono (public_spec C h4 _) fun r hr => ?_
  rw [hr, cast16 i (by omega), Array.val_to_slice, hd, he, hb]; rfl
theorem pad_spec (C : Laws φ) (hd : bytes did.val = d.did) (i : Usize) (hi : i.val < 32) {ct : Slice U8} {y} (he : bytes ct.val = y)
    (hl : y.length ≤ 2 ^ 20) (ss : Array U8 32#usize) (n : Usize) :
    groups.deal.pad did i ct ss n ⦃ r => bytes r.val = d.pad φ i.val y (bytes ss.val) n.val ∧ r.val.length = n.val ⦄ := by
  have := @usize_big
  have := length_of he
  unfold groups.deal.pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "parcel-pad" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0, Slice.length]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by simp [l3, l2, l1, l0, Slice.length]; omega)) fun f4 ⟨h4, _⟩ => ?_
  refine spec_mono (stream_spec C h4 _) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, cast16 i (by omega), Array.val_to_slice, Array.val_to_slice, hd, he]; rfl
theorem cut_bytes (N : Usize) {b : Slice U8} {y} (h : bytes b.val = y) (i : Usize) (hi : i.val + N.val ≤ y.length) :
    wipe.cut N b i ⦃ a => bytes a.val = part y i.val N.val ⦄ :=
  spec_mono (cut_spec N b i (by have := length_of h; show _ ≤ b.val.length; omega)) fun a ha => by rw [ha, bytes_part, h]
structure IsReceiver (φ : Fns) (x : groups.deal.Receiver) (u : Receiver) : Prop where
  (desc : IsDesc x.d u.d) (party : x.i.val = u.i ∧ u.i < u.d.ρ.N) (dz : bytes x.dz.val = u.dz)
  (ek : bytes x.ek.val = φ.ek u.dz ∧ x.ek.val.length = 1568)
theorem ask_spec (C : Laws φ) (seed) (b : Slice U8) (fresh) : groups.deal.Receiver.start seed b fresh
    ⦃ (Gives (Sends (IsReceiver φ)) · (Receiver.start φ (bytes seed.val) (bytes b.val) (bytes fresh.val))) ⦄ := by
  have := @usize_big
  unfold groups.deal.Receiver.start Receiver.start
  refine spec_bind (for_deal_spec C b) fun r hr => try_then hr residual_err fun x d _ h => ?_
  refine spec_bind (party_of_spec C h seed) fun r hr => try_then hr residual_err fun i j _ ⟨hi, hj⟩ => ?_
  subst hi
  have n := h.cls.three.nums
  simp only [lift, bind_tc_ok, whole_index, ct.open_slice]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes (zeros_bytes _))) fun z hz => ?_
  by_cases c : z = true
  · rw [if_pos c, need_neg fun q => q.1 (hz.1 c)]; exact (spec_ok _).2 rfl
  rw [if_neg c]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes rfl)) fun z' hz' => gate (by
    rw [hz']; exact ⟨fun q p => p.2 q, fun q => by by_contra p; exact q ⟨fun e => c (hz.2 e), p⟩⟩) rfl fun _ => ?_
  refine spec_bind (h_spec _ "link" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by simp [l3, l2, l1, l0]; omega)) fun f4 ⟨h4, _⟩ => spec_bind (secret_spec C h4 _) fun both hb => ?_
  have lb := arr_length hb
  have hb : bytes both.val = φ.H "link" [d.did, le 2 i.val, bytes seed.val, bytes fresh.val] 96 := by
    rw [hb, cast16 i (by omega), Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, h.did]; rfl
  have lb := arr_length hb
  generalize φ.H "link" _ 96 = y at hb lb
  have lb : y.length = 96 := lb
  refine spec_bind (cut_bytes _ (arr_bytes hb) _ (by simp [lb])) fun dz hdz => spec_bind (C.ek dz) fun ek ⟨e1, e2⟩ => ?_
  have hdz : bytes dz.val = y.take 64 := hdz
  rw [hdz] at e2
  have e1 : ek.val.length = 1568 := e1
  have e3 := length_of e2
  refine spec_bind (cut_bytes _ (arr_bytes hb) _ (by simp [lb])) fun rnd hr => spec_bind (identity_seed_spec seed) fun w hw => ?_
  have hr : bytes rnd.val = y.drop 64 := hr.trans (List.take_of_length_le (by simp [lb]))
  refine spec_bind (asked_spec C h.did i (by omega) (deref_bytes e2) (by omega)) fun a ha => ?_
  refine spec_bind (C.sign w _ _ rnd context_len) fun o ⟨o1, o2⟩ => ?_
  rw [hw, context_bytes, Array.val_to_slice, ha, hr] at o2
  rw [← o2]
  rcases o with _ | sig
  · exact (spec_ok _).2 rfl
  · have : sig.val.length = 4627 := o1 sig rfl
    exact spec_bind (join_bytes (deref_bytes e2) (deref_bytes rfl) (by simp; omega)) fun r hr =>
      (spec_ok _).2 ⟨⟨h, ⟨rfl, hj⟩, hdz, e2, e1⟩, hr⟩
variable {x : groups.deal.Receiver} {u : Receiver}
theorem by_dealer (C : Laws φ) (h : IsReceiver φ x u) (b : Slice U8) :
    groups.deal.Receiver.signed_by_dealer x b ⦃ r => r = true ↔ u.Signed φ (bytes b.val) ⦄ := by
  have := @usize_big
  have := kem_val; have := signature_val
  have n := h.desc.cls.three.nums
  have := h.party
  unfold groups.deal.Receiver.signed_by_dealer Receiver.Signed
  refine spec_bind (record_len h.desc.cls) fun i ⟨hi, _⟩ => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (size_spec h.desc.cls) fun i2 ⟨h2, _⟩ => ?_
  step as ⟨e, he⟩
  step as ⟨i4, h4⟩
  have e1 : e.val = 1568 + recordLen u.d.ρ + storeLen u.d.ρ := by omega
  rw [← e1]
  split_ifs with c
  · have c : (bytes b.val).length = e.val + 4627 := by simpa [UScalar.eq_equiv, h4, signature_val] using c
    simp only [lift, bind_tc_ok]
    refine spec_bind (dealer_spec h.desc) fun s hs => spec_bind (slice_to rfl e (by omega)) fun s2 e2 => ?_
    refine spec_bind (signed_spec C h.desc.did x.i (by omega) (deref_bytes h.ek.1) e2
      ⟨by rw [← length_of h.ek.1, h.ek.2]; norm_num, by rw [List.length_take]; omega⟩) fun a ha => ?_
    refine spec_bind (slice_from rfl e (by omega)) fun s4 e4 => spec_mono (C.verify _ _ _ _) fun r hr => ?_
    rw [hr, hs, context_bytes, Array.val_to_slice, ha, e4, h.party.1, and_iff_right c]
  · refine (spec_ok _).2 ⟨nofun, fun q => (c ?_).elim⟩
    simpa [UScalar.eq_equiv, h4, signature_val] using q.1
theorem drawn_test {s v} {y : Record} {i : Usize} {b} (hs : IsSource s y.d.ρ y.sid y.salt) (hi : i.val < y.d.ρ.N) (hv : IsBody v y.d.ρ i.val b) :
    groups.store.draws s i v ⦃ r => r = true ↔ (y.held i.val b).drawn = some (y.stored b) ⦄ := by
  unfold groups.store.draws
  refine spec_bind (drawn_spec (knows_of hs hi hv)) fun o ho => ?_
  rcases o with _ | w
  · exact (spec_ok _).2 (by rw [← ho]; simp)
  simp only [whole_index, bind_tc_ok]
  exact spec_mono (same_bytes (arr_bytes rfl) (arr_bytes hv.drawn)) fun r hr => by rw [hr, ← ho]; simp [Record.stored]
theorem open_spec (C : Laws φ) (h : IsReceiver φ x u) (b : Slice U8) (hb : (bytes b.val).length = 1568 + recordLen u.d.ρ + storeLen u.d.ρ + 4627)
    (host) : groups.deal.Receiver.open x b host ⦃ (Gives (fun t y => bytes t.kid.val = y.1 ∧ t.i.val = u.i ∧ bytes t.string.val = y.2) ·
      (u.opened φ (bytes b.val) (bytes host.val))) ⦄ := by
  have := @usize_big
  have ke := kem_val; have := seal_val
  have n := h.desc.cls.three.nums
  have := h.party
  unfold groups.deal.Receiver.open Receiver.opened
  refine spec_bind (record_len h.desc.cls) fun i ⟨hi, _⟩ => ?_
  step as ⟨a, ha⟩
  refine spec_bind (size_spec h.desc.cls) fun len ⟨hl, _⟩ => ?_
  refine spec_bind (slice_part rfl _ a (n := recordLen u.d.ρ) (by omega) (by omega)) fun s hs => spec_bind (record_read h.desc s) fun r hr => ?_
  rw [hs, ke] at hr
  refine try_then hr residual_err fun rx y _ ⟨hy, ed⟩ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, wipe.Wiped.new]
  refine spec_bind (slice_to rfl _ (by omega)) fun s1 e1 => ?_
  rw [ke] at e1
  have l1 : s1.val.length = 1568 := by rw [length_of e1, List.length_take]; omega
  refine spec_bind (C.dec _ s1 l1) fun ss hss => spec_bind (slice_to rfl _ (by omega)) fun s2 e2 => ?_
  rw [ke] at e2
  rw [h.dz, e1] at hss
  refine spec_bind (pad_spec C h.desc.did x.i (by omega) e2 (by rw [List.length_take]; omega) ss len) fun o ⟨o1, o2⟩ => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (slice_part rfl a i1 (n := storeLen u.d.ρ) (by omega) (by omega)) fun s4 e4 => ?_
  have l4 : s4.val.length = storeLen u.d.ρ := by rw [length_of e4, part_length _ (by omega)]
  refine spec_bind (xor_spec _ s4 (by show o.val.length = s4.val.length; omega)) fun s5 ⟨e5, l5⟩ => ?_
  have l5 : s5.val.length = storeLen u.d.ρ := l5.trans (o2.trans hl)
  have e5 : bytes s5.val = xorBytes (u.d.pad φ u.i ((bytes b.val).take 1568) (φ.dec u.dz ((bytes b.val).take 1568)) (storeLen u.d.ρ))
      (part (bytes b.val) (1568 + recordLen u.d.ρ) (storeLen u.d.ρ)) := by
    rw [e5, e4, ha, hi, ke, ← hss, ← hl, ← h.party.1, ← o1]; rfl
  refine spec_bind (record_source hy) fun so hso => spec_bind (store_read hy x.i _) fun r1 hr1 => ?_
  rw [deref_val] at hr1
  rw [← e5, ← h.party.1]
  refine try_then hr1 residual_err fun v _ _ hv => spec_bind (drawn_test hso (by rw [ed]; omega) hv) fun z hz => gate' hz rfl fun _ => ?_
  have ly : rx.bytes.val.length = recordLen u.d.ρ := by rw [length_of hy.text, hy.len, ed]
  have ly' : rx.bytes.len.val = recordLen u.d.ρ := by simpa using ly
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  refine spec_bind (append_spec _ _ (by simp [ly]; omega)) fun v2 ⟨f2, g2⟩ => spec_bind (append_spec _ _ (by simp [g2, ly, l5]; omega))
    fun v3 ⟨f3, g3⟩ => spec_bind (seal_spec C host _ v3 (by simp [g3, g2, ly, l5]; omega)) fun v4 f4 => ?_
  refine spec_bind (record_name hy) fun nm hn => (spec_ok _).2 ⟨hn, cast16 _ (by omega), ?_⟩
  have : groups.deal.DEALT.val = 2 := by unfold groups.deal.DEALT; rfl
  rw [f4, f3, f2, this, deref_val, deref_val, hy.text]; rfl
theorem take_spec (C : Laws φ) (h : IsReceiver φ x u) (b : Slice U8) (host) :
    groups.deal.Receiver.take x b host ⦃ (Takes x u.i · (u.take φ (bytes b.val) (bytes host.val))) ⦄ := by
  unfold groups.deal.Receiver.take Receiver.take
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes (zeros_bytes _))) fun z hz => ?_
  have hz : z = true ↔ bytes host.val = zeros 32 := hz
  by_cases c : z = true
  · rw [if_pos c, if_pos (hz.1 c)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg c, if_neg fun q => c (hz.2 q)]
  refine spec_bind (by_dealer C h b) fun s hs => ?_
  by_cases g : s = true
  · rw [if_pos g, if_neg (not_not.2 (hs.1 g))]
    refine spec_bind (open_spec C h b (hs.1 g).1 host) fun r hr => ?_
    rcases cases_of hr with ⟨t, y, rfl, e, a1, a2, a3⟩ | ⟨e, rfl, e'⟩
    · rw [e]
      exact (spec_ok _).2 ⟨(spec_ok _).2 a1, (spec_ok _).2 a2, (spec_ok _).2 (deref_bytes a3)⟩
    · rw [e']; exact (spec_ok _).2 rfl
  · rw [if_neg g, if_pos fun q => g (hs.2 q)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
end Deal
end Refine.RimeEarned.Groups
