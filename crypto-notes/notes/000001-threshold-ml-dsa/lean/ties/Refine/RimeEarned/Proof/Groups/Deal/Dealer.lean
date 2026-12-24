import Refine.RimeEarned.Proof.Groups.Deal.Guard
import Refine.RimeEarned.Proof.Groups.Deal.Seed
/-! # The dealer: steps 3 to 5 -/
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
structure IsDeal (φ : Fns) (x : groups.deal.Deal) (u : Deal) : Prop where
  (desc : IsDesc x.d u.x.d) (signing : bytes x.signing.val = identitySeed u.seed) (key : bytes x.key.val = u.key)
  (links : owned x.links.val = u.links ∧ u.links.length = u.x.d.ρ.N ∧ ∀ i < u.x.d.ρ.N, u.links[i]!.length = 1568 ∧ φ.valid u.links[i]!)
  (source : IsSource x.source u.x.d.ρ (sidOf u.key) (saltOf u.key)) (record : IsRecord x.record u.x)
  (bodies : x.bodies.val.length = u.x.d.ρ.N ∧ ∀ i < u.x.d.ρ.N,
    HasBody x.bodies.val[i]! (seeded u.x.d.ρ u.key i) (pairs u.key i) fun p => (u.share i p).val)
/-- x holds the deal u, with its guard. -/
def Kept (φ : Fns) (x : groups.deal.Deal) (u : Deal) : Prop := IsDeal φ x u ∧ groups.deal.waiting x = ok x.guard
theorem IsDeal.waits {x u} (h : IsDeal φ x u) : groups.deal.waiting x ⦃ r => Kept φ { x with guard := r } u ⦄ :=
  spec_mono (waiting_ends x fun i hi => (h.bodies.2 i (h.bodies.1 ▸ hi)).share.1.1) fun _ e =>
    ⟨⟨h.desc, h.signing, h.key, h.links, h.source, h.record, h.bodies⟩, e⟩
theorem Kept.guarded {x u} (h : Kept φ x u) : groups.deal.guarded x = ok true := by
  suffices q : groups.deal.guarded x ⦃ (· = true) ⦄ by obtain ⟨_, e, rfl⟩ := spec_imp_exists q; exact e
  unfold groups.deal.guarded
  simp only [h.2, whole_index, bind_tc_ok]
  exact spec_mono (same_spec _ _) fun _ q => q.2 rfl
def IsDigest (x : groups.deal.Drawn) (y : Digest) : Prop := bytes x.sid.val = y.sid ∧ x.i.val = y.i ∧ bytes x.digest.val = y.value
theorem knows {x : groups.copies.Source} {key v share} {i : Usize} (h : IsSource x ρ (sidOf key) (saltOf key)) (hi : i.val < ρ.N)
    (hv : HasBody v (seeded ρ key i.val) (pairs key i.val) share) : Knows x i v.seeds (seeded ρ key i.val) := ⟨h, ⟨rfl, hi⟩, hv.own, hv.shared⟩
theorem kept {v w k pair share x} (h : HasBody v k pair share) (e : w.pairs = v.pairs ∧ w.seeds = v.seeds) (hs : Residues 7 w.share.val x) :
    HasBody w k pair fun p => (x p).val := ⟨e.1 ▸ h.pairs, e.2 ▸ h.own, e.2 ▸ h.shared, hs, fun p _ => by
  have := ZMod.val_lt (x p)
  have := prime_eq
  omega⟩
/-- The part of party i, and the sum of those below k that drew. -/
def partOf (ρ : Row) (key : Bytes) (i : ℕ) : Option (ℕ → ℤ) := (seeded ρ key i).part (draw key 3 (2 ^ i) 64)
def parts (ρ : Row) (key : Bytes) (k : ℕ) : ℕ → ℤ := ((List.range k).map fun i => (partOf ρ key i).getD 0).sum
theorem new_loop {c : groups.class.Class} (h : IsClass c ρ) (key : Array U8 64#usize) {x}
    (hx : IsSource x ρ (sidOf (bytes key.val)) (saltOf (bytes key.val))) (n : Usize) (hn : n.val = ρ.N) (s : alloc.vec.Vec SignedPoly)
    (hs : Holds 15 s.val 0) : groups.deal.Deal.new_loop ⟨0#usize, n⟩ c.row c.alpha c.weights key x (alloc.vec.Vec.new _) true s
      ⦃ r => r.1.val.length = ρ.N ∧ (∀ i < ρ.N, HasBody r.1.val[i]! (seeded ρ (bytes key.val) i) (pairs (bytes key.val) i) fun _ => 0) ∧
        (r.2.1 = true ↔ ∀ i < ρ.N, (partOf ρ (bytes key.val) i).isSome) ∧ Holds 15 r.2.2.val (parts ρ (bytes key.val) ρ.N) ∧
        Within 3840 (2 ^ 22) (parts ρ (bytes key.val) ρ.N) ⦄ := by
  have := @usize_big
  have nums := h.three.nums
  unfold groups.deal.Deal.new_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec groups.store.Body × Bool × alloc.vec.Vec SignedPoly) => r.1.val.length = k ∧
    (∀ i < k, HasBody r.1.val[i]! (seeded ρ (bytes key.val) i) (pairs (bytes key.val) i) fun _ => 0) ∧
    (r.2.1 = true ↔ ∀ i < k, (partOf ρ (bytes key.val) i).isSome) ∧ Holds 15 r.2.2.val (parts ρ (bytes key.val) k) ∧
    Within 3840 (k * 2 ^ 15) (parts ρ (bytes key.val) k)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp, hs, fun p _ => by simp [parts]⟩ ?_ ?_
  · rintro i it it' ⟨b, good, t⟩ hi en ⟨a1, a2, a3, a4, a5⟩
    dsimp only at a1 a2 a3 a4
    unfold groups.deal.Deal.new_loop.body
    simp only [en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (seeded_spec h key i (by omega)) fun v hv => ?_
    step as ⟨b', hb⟩
    have at' : b'.val[i.val]! = v := by rw [hb, ← a1]; simp
    refine spec_bind (vec_index b' i (by simp [hb, a1])) fun v' hv' => ?_
    rw [hv', at']
    refine spec_bind (add_part_spec (knows hx (by omega) hv) key _ a4 a5 (by omega)) fun ⟨g, t'⟩ ⟨g1, g2, g3⟩ => ?_
    have next : parts ρ (bytes key.val) (i.val + 1) = parts ρ (bytes key.val) i.val + (partOf ρ (bytes key.val) i.val).getD 0 := by
      simp [parts, List.range_succ]
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, a1], fun j hj => ?_, ?_, next ▸ g2, fun p hp => ?_⟩
    · by_cases c : j = i.val
      · rw [c, at']; exact hv
      · have := a2 j (by omega)
        rwa [hb, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]
    · rw [Bool.and_eq_true, a3, Nat.forall_lt_succ_right]; exact and_congr_right fun _ => g1
    · rw [next]; exact (g3 p hp).trans (by push_cast; omega)
  · rintro it it' ⟨b, good, t⟩ en ⟨a1, a2, a3, a4, a5⟩
    unfold groups.deal.Deal.new_loop.body
    simp only [en, bind_tc_ok]
    rw [hn] at a1 a2 a3 a4 a5
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, a3, a4, fun p hp => (a5 p hp).trans (by omega)⟩
theorem deals_spec (C : Laws φ) {x d} (h : IsDesc x d) (seed) :
    groups.deal.deals x seed ⦃ r => r = true ↔ dealerKey φ (bytes seed.val) = .ok d.dealer ⦄ := by
  unfold groups.deal.deals
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (dealer_key_spec C seed) fun r hr => ?_
  rcases cases_of hr with ⟨vk, y, rfl, ey, hv, _⟩ | ⟨e, rfl, ey⟩ <;> rw [ey]
  · exact spec_bind (dealer_spec h) fun s hs => spec_mono (same_bytes hs (deref_bytes hv)) fun z hz => by
      rw [hz, Except.ok.injEq, eq_comm]
  · exact (spec_ok _).2 (by simp)
theorem new_spec (C : Laws φ) (seed) (b : Slice U8) (asks : Slice (alloc.vec.Vec U8)) (fresh)
    (he : Deal.Ends φ (bytes seed.val) (bytes b.val) (owned asks.val) (bytes fresh.val)) : groups.deal.Deal.new seed b asks fresh
      ⦃ (Gives (Kept φ) · (Deal.start φ (bytes seed.val) (bytes b.val) (owned asks.val) (bytes fresh.val))) ⦄ := by
  have := @usize_big
  unfold groups.deal.Deal.new Deal.start Deal.opens
  simp only [bind_assoc, pure_bind]
  refine spec_bind (for_deal_spec C b) fun r hr => try_then hr residual_err fun x d hd h => ?_
  have n := h.cls.three.nums
  refine spec_bind (deals_spec C h seed) fun z0 h0 => gate' h0 rfl fun hy => ?_
  simp only [lift, bind_tc_ok, whole_index, ct.open_slice, wipe.Wiped.new, alloc.vec.Vec.deref_mut]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes (zeros_bytes _))) fun z hz => ?_
  by_cases c : z = true
  · rw [if_pos c, need_neg fun q => q.1 (hz.1 c)]; exact (spec_ok _).2 rfl
  rw [if_neg c]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes rfl)) fun z' hz' => ?_
  by_cases c' : z' = true
  · rw [if_pos c', need_neg fun q => q.2.1 (hz'.1 c')]; exact (spec_ok _).2 rfl
  rw [if_neg c']
  refine spec_bind (class_n h.cls) fun n1 h1 => gate (by
    have a : bytes fresh.val ≠ zeros 64 := fun e => c (hz.2 e)
    have a' : bytes fresh.val ≠ bytes seed.val := fun e => c' (hz'.2 e)
    simp [UScalar.eq_equiv, h1, owned, a, a']) rfl fun pass => ?_
  have la := pass.2.2
  have la' : asks.val.length = d.ρ.N := by simpa [owned] using la
  refine spec_bind (link_keys_spec C h asks la') fun r hr => try_then hr residual_err fun links _ ok' hl => ?_
  have ok' : ∀ i < d.ρ.N, d.TrueAsk φ i (owned asks.val)[i]! := by
    by_contra q; rw [need_neg q] at ok'; cases ok'
  have he := he d (by rw [Deal.opens, hd, ok_bind, need_pos hy, ok_bind, need_pos pass, ok_bind, need_pos ok']; rfl)
  refine spec_bind (h_spec _ "deal-bytes" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨g0, l0⟩ => ?_
  refine spec_bind (part_spec g0 _ (by simp [l0]; omega)) fun f1 ⟨g1, l1⟩ => ?_
  refine spec_bind (part_spec g1 _ (by simp [l1, l0]; omega)) fun f2 ⟨g2, l2⟩ => ?_
  refine spec_bind (part_spec g2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨g3, _⟩ => spec_bind (secret_spec C g3 _) fun w hw => ?_
  refine spec_bind (hx_spec _ "deal" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 k0 => ?_
  refine spec_bind (k0.part _ (by simp)) fun x1 k1 => spec_bind (class_digest h.cls) fun a ha => spec_bind (k1.part _ (by simp)) fun x2 k2 => ?_
  refine spec_bind (k2.part _ (by simp)) fun x3 k3 => spec_bind (k3.secret _) fun key hk => ?_
  have hk : bytes key.val = d.dealKey φ (bytes seed.val) (bytes fresh.val) := by
    rw [hk]; simp only [Array.val_to_slice, hw, ha, h.did]; rfl
  rw [← hk] at he ⊢
  refine spec_bind (draw_spec _ key _ _) fun names hn => ?_
  have hn : bytes names.to_slice.val = draw (bytes key.val) 0 0 160 := arr_bytes hn
  refine spec_bind (digest_at_spec _ _ (by simp)) fun sid e1 => spec_bind (digest_at_spec _ _ (by simp)) fun salt e2 => ?_
  have e1 : bytes sid.val = sidOf (bytes key.val) := by rw [e1, bytes_part, hn]; rfl
  have e2 : bytes salt.val = saltOf (bytes key.val) := by rw [e2, bytes_part, hn]; rfl
  refine spec_bind (cut_bytes _ hn _ (by simp [draw, first_length])) fun w' e3 => spec_bind (matrix_seed_spec _ _) fun rho er => ?_
  have e3 : bytes rho.val = rhoOf (bytes key.val) := er ▸ e3
  refine spec_bind (source_new h.cls sid salt) fun src hsrc => spec_bind (class_polys h.cls) fun np hp => ?_
  rw [e1, e2] at hsrc
  refine spec_bind (copies _ (fun _ => rfl) _ _) fun v hv => spec_bind (class_n h.cls) fun n2 h2 => ?_
  refine spec_bind (new_loop h.cls key hsrc n2 h2 v ⟨by simp [hv, hp], fun p q => ?_⟩) fun ⟨bodies, good, t⟩ ⟨b1, b2, b3, b4, b5⟩ => ?_
  · have := cell_replicate 0#i32 15 p q
    rw [← hp, ← hv] at this
    exact congrArg (·.val) this
  dsimp only at b1 b2 b3 b4
  have lt : t.val.length = 15 := b4.1
  refine spec_bind (class_l h.cls) fun l el => ?_
  step as ⟨s20, e20, _⟩
  have e20 : Holds 7 s20.val (parts d.ρ (bytes key.val) d.ρ.N) := by rw [e20, List.slice_zero_j, el]; exact b4.take (by norm_num)
  refine spec_bind (residues_spec s20 e20) fun fst hf => spec_bind (class_t h.cls) fun T hT => ?_
  refine spec_bind (share_out_spec h.cls.three T hT key _ (res_deref hf) _ ⟨b1, fun i hi => ⟨(b2 i hi).share.1.1, fun p q =>
    ((b2 i hi).share.1.2 p q).trans (by simp)⟩⟩ he) fun bs ⟨s1, s2⟩ => ?_
  rw [map_eq_pure_bind, bind_assoc, show (fun i => (seeded d.ρ (bytes key.val) i).part (draw (bytes key.val) 3 (2 ^ i) 64)) =
    partOf d.ρ (bytes key.val) from rfl, mapM_opt 0]
  by_cases cg : good = true
  swap
  · rw [if_neg cg, if_neg fun q => cg (b3.2 fun i hi => q i (List.mem_range.2 hi))]; exact (spec_ok _).2 rfl
  rw [if_pos cg, if_pos fun i hi => b3.1 cg i (List.mem_range.1 hi)]
  show _ ⦃ (Gives _ · (need (AddsUp d.ρ (parts d.ρ (bytes key.val) d.ρ.N) (shared d.ρ (bytes key.val) (parts d.ρ (bytes key.val) d.ρ.N)))
    .nobody >>= _)) ⦄
  refine spec_bind (class_t h.cls) fun T' hT' => spec_bind (adds_up_spec h.cls.three T' hT' _ (by rwa [deref_val]) _ (res_deref hf))
    fun ad had => gate' had rfl fun _ => ?_
  refine spec_bind (image_spec h.cls rho _ (by rwa [deref_val]) b5) fun r hr => ?_
  rw [e3] at hr
  refine try_then hr residual_err fun im tt _ ⟨i1, i2⟩ => ?_
  refine spec_bind (record_new h sid salt rho _ (by rwa [deref_val]) i2) fun r hr => ?_
  rw [e1, e2, e3] at hr
  rcases cases_of hr with ⟨rx, y, rfl, e, hy', ed⟩ | ⟨e, rfl, e'⟩
  swap
  · rw [e']; exact (spec_ok _).2 rfl
  rw [e]
  subst ed
  refine spec_bind (identity_seed_spec seed) fun w1 hw1 => ?_
  refine spec_bind (IsDeal.waits (φ := φ) (u := ⟨y, bytes seed.val, bytes key.val, (owned asks.val).map (List.take 1568 ·), _⟩)
    ⟨h, hw1, rfl, ⟨hl, by simpa using la, fun i hi => ?_⟩, hsrc, hy', s1.1,
    fun i hi => kept (b2 i hi) (s2 i) (s1.2 i hi)⟩) fun _ q => (spec_ok _).2 q
  have := ok' i hi
  rw [getElem!_pos _ _ (la ▸ hi)] at this
  dsimp only
  rw [getElem!_pos _ _ (by simpa [la] using hi), List.getElem_map]
  exact ⟨by rw [List.length_take, this.1]; rfl, this.2.1⟩
variable {x : groups.deal.Deal} {u : Deal}
theorem drawn_call (k : Kept φ x u) (i : Usize) : groups.deal.Deal.drawn x i ⦃ (Gives IsDigest · (u.drawn i.val)) ⦄ := by
  have h := k.1
  unfold groups.deal.Deal.drawn Deal.drawn
  rw [k.guarded, bind_tc_ok, if_pos rfl]
  refine gate (by simp [h.bodies.1]) rfl fun hi => spec_bind (vec_index _ i (by rw [h.bodies.1]; exact hi)) fun b hb => ?_
  refine spec_bind (drawn_spec (knows h.source hi (hb ▸ h.bodies.2 _ hi))) fun o ho => ?_
  rw [← ho]
  rcases o with _ | g
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨h.source.names.1, rfl, rfl⟩
theorem parcel_spec (C : Laws φ) (h : IsDeal φ x u) (i : Usize) (hi : i.val < u.x.d.ρ.N) : groups.deal.Deal.parcel x i
    ⦃ r => let z := u.parcel φ i.val (bytes (x.bodies.val[i.val]!).drawn.val); bytes r.val = z.getD [] ∧ (r.val = [] ↔ z = none) ⦄ := by
  have := @usize_big
  have n := h.desc.cls.three.nums
  obtain ⟨k1, k2, k3⟩ := h.links
  have ll : x.links.val.length = u.x.d.ρ.N := by rw [← k2, ← k1, owned_length]
  have at' : bytes (x.links.val[i.val]!).val = u.links[i.val]! := by rw [getElem!_pos _ _ (by omega), owned_get, k1]
  have lr : x.record.bytes.val.length = 6182 := by rw [length_of h.record.text, h.record.len, recordLen, n.2.2.1]
  have sl : storeLen u.x.d.ρ ≤ 2 ^ 19 := by unfold storeLen; omega
  unfold groups.deal.Deal.parcel Deal.parcel
  simp only [lift, bind_tc_ok, ct.open_slice, alloc.vec.Vec.deref_mut]
  refine spec_bind (vec_index _ i (by rw [h.bodies.1]; exact hi)) fun b hb => ?_
  refine spec_bind (write_spec h.record (k := seeded u.x.d.ρ u.key i.val) rfl i ⟨rfl, hi⟩ (hb ▸ h.bodies.2 _ hi)) fun st ⟨w1, w2⟩ => ?_
  have w2 : st.val.length = storeLen u.x.d.ρ := w2
  rw [hb] at w1
  refine spec_bind (vec_index _ i (by omega)) fun ek hek => spec_bind (one_shl i (by omega)) fun b1 e1 => ?_
  have hek : bytes ek.val = u.links[i.val]! := hek ▸ at'
  refine spec_bind (draw_spec _ _ _ b1) fun w hw => spec_bind (C.enc _ w (by show ek.deref.val.length = _; rw [deref_val, length_of hek, (k3 _ hi).1])
    (by rw [deref_val, hek]; exact (k3 _ hi).2)) fun ⟨ct, ss⟩ ⟨c1, c2⟩ => ?_
  have c1 : ct.val.length = 1568 := c1
  rw [deref_val, hek, hw, h.key, e1] at c2
  have c2 : φ.enc u.links[i.val]! (draw u.key 4 (2 ^ i.val) 32) = (bytes ct.val, bytes ss.val) := c2.symm
  refine spec_bind (pad_spec C h.desc.did i (by omega) (deref_bytes rfl) (by simp; omega) ss _) fun pd ⟨p1, p2⟩ => ?_
  simp only [vec_len_val] at p1 p2
  refine spec_bind (xor_spec _ _ (by show st.val.length = pd.deref.val.length; rw [deref_val, p2])) fun bx ⟨x1, x2⟩ => ?_
  have x2 : bx.val.length = storeLen u.x.d.ρ := x2.trans w2
  have x1 : bytes bx.val = xorBytes (bytes st.val) (u.x.d.pad φ i.val (bytes ct.val) (bytes ss.val) (bytes st.val).length) := by
    rw [x1, deref_val, p1, bytes_length]; rfl
  refine spec_bind (append_spec ct _ (by simp [c1, lr])) fun o1 ⟨f1, g1⟩ => spec_bind (append_spec o1 _ (by simp [g1, c1, lr, x2]; omega))
    fun o2 ⟨f2, g2⟩ => ?_
  have g2 : o2.val.length = 1568 + 6182 + storeLen u.x.d.ρ := by simpa [g1, c1, lr, x2] using g2
  rw [f1, deref_val, deref_val, h.record.text, show bytes (alloc.vec.Vec.val ⟨bx⟩) = _ from x1, w1] at f2
  refine spec_bind (one_shl i (by omega)) fun b2 e2 => spec_bind (draw_spec _ _ _ b2) fun rnd hr => spec_bind (vec_index _ i (by omega)) fun ek' hek' => ?_
  refine spec_bind (signed_spec C h.desc.did i (by omega) (deref_bytes (hek' ▸ at')) (deref_bytes f2)
    ⟨by rw [(k3 _ hi).1]; norm_num, by rw [← length_of f2]; omega⟩) fun a ha => spec_bind (C.sign _ _ _ rnd context_len) fun o ⟨o1, o2⟩ => ?_
  rw [h.signing, context_bytes, Array.val_to_slice, ha, hr, h.key, e2] at o2
  simp only [c2]
  erw [← o2]
  rcases o with _ | sig
  · exact (spec_ok _).2 ⟨rfl, by simp⟩
  · have : sig.val.length = 4627 := o1 sig rfl
    refine spec_mono (join_bytes (deref_bytes f2) (deref_bytes rfl) (by rw [← length_of f2]; simp; omega)) fun r hr => ⟨hr, ?_⟩
    have := length_of hr
    rw [List.length_append, ← length_of f2] at this
    simp only [Option.map_some, reduceCtorEq, iff_false]
    intro q; rw [q, List.length_nil] at this; omega
theorem finish_spec (C : Laws φ) (k : Kept φ x u) (v : alloc.vec.Vec groups.deal.Drawn) {l} (hl : List.Forall₂ IsDigest v.val l) :
    groups.deal.Deal.finish x v
      ⦃ (Gives (fun r y => bytes r.kid.val = y.1 ∧ Same r.record y.2.1 ∧ owned r.parcels.val = y.2.2) · (u.finish φ l)) ⦄ := by
  have h := k.1
  have := @usize_big
  have n := h.desc.cls.three.nums
  have ll := hl.length_eq
  have at' (i : ℕ) (hi : i < v.val.length) : IsDigest v.val[i] l[i]! := by
    rw [getElem!_pos _ _ (ll ▸ hi)]; exact (List.forall₂_iff_get.1 hl).2 i hi (ll ▸ hi)
  have whole : groups.deal.Deal.whole x v.deref ⦃ r => r = true ↔ l.length = u.x.d.ρ.N ∧ ∀ i < l.length, l[i]!.sid = sidOf u.key ∧ l[i]!.i = i ⦄ := by
    unfold groups.deal.Deal.whole groups.deal.Deal.whole_loop
    refine spec_mono (all_loop _ (fun i => l[i]!.sid = sidOf u.key ∧ l[i]!.i = i) _ _ _ (by simp) ?_ ?_) fun r hr => by
      simpa [UScalar.eq_equiv, ll, h.bodies.1] using hr
    · intro i it it' g _ hi en
      have hi : i.val < v.val.length := by simpa using hi
      obtain ⟨a1, a2, _⟩ := at' _ hi
      unfold groups.deal.Deal.whole_loop.body groups.deal.Deal.owns
      simp only [en, bind_tc_ok, bind_assoc]
      step as ⟨y, hy⟩
      obtain rfl : y = v.val[i.val] := by rw [hy]; simp
      rw [array_eq, bind_tc_ok, ← a1, ← a2, ← h.source.names.1, bytes_inj]
      by_cases c : v.val[i.val].sid = x.source.sid
      · rw [if_pos (decide_eq_true c), bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simp [c, UScalar.eq_equiv]⟩
      · rw [if_neg fun q => c (of_decide_eq_true q), bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, ⟨fun q => by simp at q, fun q => (c (Aeneas.Std.Array.ext _ _ q.2.1)).elim⟩⟩
    · intro it it' g en
      unfold groups.deal.Deal.whole_loop.body
      simp [en]
  unfold groups.deal.Deal.finish Deal.finish
  rw [k.guarded, bind_tc_ok, if_pos rfl]
  refine spec_bind whole fun b hb => gate' hb rfl fun q => ?_
  have lv : v.val.length = u.x.d.ρ.N := ll.trans q.1
  have run : groups.deal.Deal.finish_loop ⟨0#usize, v.len⟩ x v (alloc.vec.Vec.new _) true ⦃ r => IsDeal φ r.1 u ∧
      owned r.2.1.val = (List.range u.x.d.ρ.N).map (fun i => (u.parcel φ i l[i]!.value).getD []) ∧
      (r.2.2 = true ↔ ∀ i < u.x.d.ρ.N, (u.parcel φ i l[i]!.value).isSome) ⦄ := by
    unfold groups.deal.Deal.finish_loop
    refine index_loop _ (fun k (r : groups.deal.Deal × alloc.vec.Vec (alloc.vec.Vec U8) × Bool) => IsDeal φ r.1 u ∧
      owned r.2.1.val = (List.range k).map (fun i => (u.parcel φ i l[i]!.value).getD []) ∧
      (r.2.2 = true ↔ ∀ i < k, (u.parcel φ i l[i]!.value).isSome)) _ _ _ _ (by simp) ⟨h, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨y, ps, good⟩ hi en ⟨a1, a2, a3⟩
      have hi : i.val < v.val.length := by simpa using hi
      dsimp only at a1 a2 a3
      have lp : ps.val.length = i.val := by simpa [owned] using congrArg List.length a2
      have lb := a1.bodies.1
      unfold groups.deal.Deal.finish_loop.body
      simp only [en, bind_tc_ok, lift, Array.to_slice_mut, whole_index]
      refine spec_bind (vec_write _ i (by omega)) fun ⟨bd, back⟩ ⟨hbd, hback⟩ => ?_
      step as ⟨dg, hdg⟩
      have e1 : bytes dg.digest.val = l[i.val]!.value := hdg ▸ (at' _ hi).2.2
      refine spec_bind (copy_into bd.drawn (arr_bytes e1) (arr_length e1)) fun t ht => ?_
      have a1' : IsDeal φ { y with bodies := back { bd with drawn := bd.drawn.from_slice t } } u := ⟨a1.desc, a1.signing, a1.key, a1.links,
        a1.source, a1.record, by simpa [hback] using lb, fun j hj => by
          have := a1.bodies.2 j hj
          dsimp only
          rw [hback, get_set _ _ _ _ (by omega)]
          split_ifs with c
          · rw [c, ← hbd] at this; rw [c]; exact ⟨this.pairs, this.own, this.shared, this.share⟩
          · exact this⟩
      refine spec_bind (parcel_spec C a1' i (by omega)) fun p hp => ?_
      simp only [hback, get_set _ _ _ _ (show i.val < y.bodies.val.length by omega), if_true, ht] at hp
      step as ⟨ps', hps⟩
      refine spec_bind (vec_index ps' i (by simp [hps, lp])) fun p' hp' => ?_
      obtain rfl : p' = p := by rw [hp', hps, ← lp]; simp
      step as ⟨e, he⟩
      refine ⟨_, rfl, a1', by rw [hps, List.range_succ, List.map_append, ← a2]; simp [owned, hp.1], ?_⟩
      rw [Bool.and_eq_true, a3, Nat.forall_lt_succ_right, Option.isSome_iff_ne_none, Ne, ← hp.2]
      simp [he]
    · rintro it it' ⟨y, ps, good⟩ en a
      unfold groups.deal.Deal.finish_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lv] using a⟩
  refine spec_bind run fun ⟨y, ps, good⟩ ⟨a1, a2, a3⟩ => ?_
  show (if good = true then _ else _) ⦃ _ ⦄
  rw [mapM_opt []]
  by_cases c : good = true
  · rw [if_pos c, if_pos fun i hi => a3.1 c i (List.mem_range.1 hi)]
    refine spec_bind (record_name a1.record) fun a ha => ?_
    rw [vec_clone, bind_tc_ok]
    exact (spec_ok _).2 ⟨ha, a1.record.text, a2⟩
  · rw [if_neg c, if_neg fun q => c (a3.2 fun i hi => q i (List.mem_range.2 hi))]; exact (spec_ok _).2 rfl
end Deal
end Refine.RimeEarned.Groups
