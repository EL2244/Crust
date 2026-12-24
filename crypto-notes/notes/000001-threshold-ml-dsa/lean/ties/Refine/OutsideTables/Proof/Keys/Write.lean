import Refine.OutsideTables.Proof.Keys.Record
import Refine.OutsideTables.Proof.Values.Streams
import Refine.OutsideTables.Proof.Draw
import Refine.Frazil.Proof.Sources
/-! # The stored form of a share, its digest and its MACs -/
noncomputable section
namespace Refine.OutsideTables.Proof.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Record Share Keygen Host)
open seed_engine.keys (Keys Terms)
open Refine.Frazil (GroupOn Read ShareOn Listed Seeded Serves Sized groupBytes deg heldBits)
open Refine.Frazil.Proof (group_decode_spec group_encode_on group_inj group_bytes_spec groupBytes_length)
open Refine.Frazil.Proof.Keys (full_slice)
open Refine.SeedEngine.Large (P)
open Refine.OutsideTables.Proof.Pairs (array_inj)
open Refine.Frazil.Proof.Keys (planeBytes plane_eq plane_le pack_length map_mod nats_lt P_lt gamma_val both_val flat_length)
set_option linter.unusedSimpArgs false

theorem kLen (y : K) : (kBytes y).length = 32 := le_length ..
theorem lock_length (v : Vals) : (valBytes (4, 1) v).length = 57 := by simp [valBytes, Large.pBytes, pack_length, kLen]
/-- The bytes of slot s, and the vectors of the right lengths. -/
def slotBytes (p : Profile) (x : alloc.vec.Vec U64 × forms.Both) : Bytes := pack (heldBits p.inner) (nats x.1.val) ++ valBytes (4, 1) (vals x.2)
structure Vecs (p : Profile) (s1 : List U32) (gamma : List U64) (ring : List (alloc.vec.Vec U64)) (locks : List forms.Both) : Prop where
  key : Sized 1280 q s1 ∧ Sized 128 P gamma
  ring : ring.length = slots p ∧ ∀ v ∈ ring, Sized (deg p.inner * 2816) (2 ^ heldBits p.inner) v.val
  locks : locks.length = slots p ∧ ∀ x ∈ locks, Has (4, 1) x (vals x)
theorem vecs {sh : Share} (h : FitShare sh) : Vecs sh.record.profile sh.s1.val sh.gamma.val sh.ring.val sh.locks.val := ⟨h.key, h.ring, h.locks⟩
def vectorSize (p : Profile) : ℕ := 4464 + slots p * (planeBytes p.inner + 57)
theorem size_le {p : Profile} (h : Row p) : planeBytes p.inner ≤ 61952 ∧ slots p * (planeBytes p.inner + 57) ≤ 9 * 62009 ∧ deg p.inner ≤ 8 ∧ heldBits p.inner ≤ 22 := by
  have := plane_le h.base.1.toTabled; have := sizes h; have := Frazil.Proof.Keys.sizes h.base.1.toTabled
  exact ⟨by omega, Nat.mul_le_mul (by omega) (by omega), by omega, by omega⟩
theorem slot_length {p : Profile} {x : alloc.vec.Vec U64 × forms.Both} (h : x.1.val.length = deg p.inner * 2816) :
    (slotBytes p x).length = planeBytes p.inner + 57 := by
  rw [slotBytes, List.length_append, pack_length, nats_length, h, plane_eq, lock_length]
theorem vectorBytes_length {sh : Share} (h : Vecs sh.record.profile sh.s1.val sh.gamma.val sh.ring.val sh.locks.val) :
    (vectorBytes sh).length = vectorSize sh.record.profile := by
  have : ((sh.ring.val.zip sh.locks.val).flatMap (slotBytes sh.record.profile)).length = _ :=
    flat_length fun x hx => slot_length (h.ring.2 _ (List.of_mem_zip hx).1).1
  rw [vectorBytes, List.length_append, List.length_append, pack_length, pack_length, nats_length, nats_length, h.key.1.1, h.key.2.1]
  erw [this]
  rw [List.length_zip, h.ring.1, h.locks.1, min_self, vectorSize, Nat.mul_comm (slots _)]
theorem head_spec : key.HEAD ⦃ r => r.val = 4806 ⦄ := by
  have := usize_big
  unfold key.HEAD; step*
theorem stored_bytes_spec (W : Words64) {p} (h : Row p) : Share.stored_bytes p ⦃ r => r.val = 4806 + vectorSize p ⦄ := by
  have := umax W; have z := size_le h; have := both_val; have := gamma_val
  unfold Share.stored_bytes
  step with Frazil.Proof.small_on h.base.1.toTabled as ⟨e, he⟩
  have hm := he.2.1
  step as ⟨c, hc⟩
  rw [both_val] at hc
  step with Frazil.Proof.held_on h.base.1.toTabled as ⟨w, hw⟩
  step with Wide.bytes_spec W c w (by omega) (by omega) as ⟨n, hn⟩
  rw [hc, hm, hw, plane_eq] at hn
  step with Wide.bytes_spec W 1280#usize 23#usize (by simp) (by simp) as ⟨a, ha⟩
  step with head_spec as ⟨b, hb⟩
  step as ⟨d, hd⟩
  step with Wide.bytes_spec W frazil.profile.GAMMA 49#usize (by omega) (by simp) as ⟨g, hg⟩
  rw [gamma_val] at hg
  step as ⟨i, hi⟩
  step with slots_spec W h as ⟨k, hk⟩
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  rw [hk, hl, hn] at hm
  step as ⟨r, hr⟩
  rw [hr, hm, vectorSize]; omega
theorem lock_bytes {x : forms.Both} (h : Has (4, 1) x (vals x)) : ∃ k, x.k.val = [k] ∧ valBytes (4, 1) (vals x) = pack 49 (nats x.p.val) ++ kBytes (elK k) := by
  obtain ⟨k, e⟩ := List.length_eq_one_iff.1 (Has.lens h).2
  refine ⟨k, e, ?_⟩
  rw [valBytes, ← pBytes_holds h.1]
  simp [vals, elsK, e]
theorem vectors_spec (W : Words64) (sh : Share) (row : Row sh.record.profile) (h : Vecs sh.record.profile sh.s1.val sh.gamma.val sh.ring.val sh.locks.val) :
    Share.vectors sh ⦃ r => bytes r.val.val = vectorBytes sh ⦄ := by
  have := umax W; have z := size_le row; have := sizes row
  unfold Share.vectors
  step with stored_bytes_spec W row as ⟨n, hn⟩
  unfold vectorSize at hn
  step with head_spec as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with put_values_spec W (alloc.vec.Vec.with_capacity U8 c) sh.s1.deref 23#usize (by simp) (by simp [h.key.1.1]) (by simp)
    (fun y hy => (h.key.1.2 y (by simpa using hy)).trans (by decide)) as ⟨x1, h1⟩
  have l1 : x1.val.length = 3680 := by rw [← bytes_length, h1]; simp [pack_length, h.key.1.1]
  step with put_wide_spec W x1 sh.gamma.deref 49#usize (by omega) (by simp [h.key.2.1]) (by simp) as ⟨x2, h2⟩
  rw [deref_val, map_mod (nats_lt fun x hx => (h.key.2.2 x hx).trans P_lt)] at h2
  have l2 : x2.val.length = 4464 := by rw [← bytes_length, h2, List.length_append, bytes_length, l1, pack_length, nats_length, h.key.2.1]
  step with slots_spec W row as ⟨k, hk⟩
  have lz : (sh.ring.val.zip sh.locks.val).length = slots sh.record.profile := by simp [h.ring.1, h.locks.1]
  unfold Share.vectors_loop
  refine index_loop _ (fun i (x : zeroize.Zeroizing (alloc.vec.Vec U8)) => x.val.val.length ≤ 4464 + 62009 * i ∧
    bytes x.val.val = bytes x2.val ++ ((sh.ring.val.zip sh.locks.val).take i).flatMap (slotBytes sh.record.profile)) _ _ _ _ (by simp) (by simp [l2]) ?_ ?_
  · rintro s it it' x hs e ⟨lx, hx⟩
    have hs : s.val < slots sh.record.profile := hk ▸ hs
    have r1 := h.ring.1; have r2 := h.locks.1
    simp only [Share.vectors_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have fv := h.ring.2 v (hv ▸ List.getElem_mem _)
    step with Frazil.Proof.held_on row.base.1.toTabled as ⟨w, hw⟩
    step with put_wide_spec W x.val v.deref w (by omega) (by rw [deref_val, fv.1]; omega) (by omega) as ⟨y1, e1⟩
    rw [deref_val, hw, map_mod (nats_lt fv.2)] at e1
    have m1 := Frazil.Proof.Keys.grown e1
    rw [pack_length, nats_length, fv.1, plane_eq] at m1
    step as ⟨u, hu⟩
    have fu := h.locks.2 u (hu ▸ List.getElem_mem _)
    obtain ⟨κ, ek, eb⟩ := lock_bytes fu
    step with put_wide_spec W y1 u.p.deref 49#usize (by omega) (by simp [(Has.lens fu).1]) (by simp) as ⟨y2, e2⟩
    rw [deref_val, map_mod (nats_lt fun x hx => (Has.red fu x hx).trans P_lt)] at e2
    have m2 := Frazil.Proof.Keys.grown e2
    rw [pack_length, nats_length, (Has.lens fu).1] at m2
    step as ⟨u', hu'⟩
    obtain rfl : u = u' := hu.trans hu'.symm
    have : u.k.val.length = 1 := by rw [ek]; rfl
    step as ⟨k', hk'⟩
    step as ⟨y3, e3⟩
    have m3 := Frazil.Proof.Keys.grown e3
    rw [kLen] at m3
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [e3, e2, e1, hx, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton, List.getElem_zip, slotBytes, ← hv, ← hu, eb, hk']
    simp [ek]
  · rintro it it' x e ⟨-, hx⟩
    simp only [Share.vectors_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hx, h2, h1, List.take_of_length_le (by omega)]
    simp only [with_capacity_val, bytes_nil, List.nil_append, deref_val]; rfl
theorem stores_spec (W : Words64) (k x) (hk : Fit k) (hx : FitPairs x) : key.stores k x ⦃ r => bytes r.val = storesOf k x ⦄ := by
  unfold key.stores
  step with Pairs.pairs_encode_spec W x hx as ⟨a, ha⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with Store.encode_spec W k hk as ⟨b, hb⟩
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, storesOf, ← ha, ← hb]; simp [joined, parts, Array.make]
theorem bound_spec (W : Words64) (sh : Share) (k x) (row : Row sh.record.profile) (h : Vecs sh.record.profile sh.s1.val sh.gamma.val sh.ring.val sh.locks.val)
    (hk : Fit k) (hx : FitPairs x) : Share.digest sh k x ⦃ r => bytes r.val = boundOf sh k x ⦄ := by
  unfold Share.digest
  step with stores_spec W k x hk hx as ⟨a, ha⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with vectors_spec W sh row h as ⟨b, hb⟩
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, boundOf, ← ha, ← hb]; simp [joined, parts, Array.make]
theorem share_fits_spec (W : Words64) (sh : Share) (k x) (h : FitShare sh) (hk : Fit k) (hx : FitPairs x) : Share.fits sh k x ⦃ r => (r = true ↔ MadeOn sh k x) ⦄ := by
  unfold Share.fits MadeOn
  rw [fits_spec, bind_tc_ok, ← and_assoc]
  by_cases c1 : sh.record.profile = x.profile ∧ sh.record.group.holders = x.helpers <;> by_cases c2 : k.me = sh.me <;> by_cases c3 : x.me = sh.me <;>
    simp only [c1, c2, c3, decide_true, decide_false, bind_tc_ok, if_true, if_false, spec_ok, Bool.false_eq_true, false_and, and_false, true_and,
      full_slice, lift, uncurry_apply_pair, and_self]
  step with bound_spec W sh k x h.record.row (vecs h) hk hx as ⟨d, hd⟩
  refine spec_mono (same_spec _ _) fun r hr => ?_
  rw [hr, to_slice_val, to_slice_val, ← hd, bytes_inj]
theorem macs_spec (W : Words64) (sh : Share) (k x) (h : FitShare sh) (hk : Fit k) (hx : FitPairs x) :
    Share.macs sh k x ⦃ r => Matches (fun a b => bytes a.val = b) r (if MadeOn sh k x then let p := x.profile
      .ok ((List.range' p.m.val p.n.val).flatMap fun j => keyMac (layerOf x (bytes sh.record.kid.val))[j]! sh.record sh.me.val j) else .error .Order) ⦄ := by
  have := umax W; have := sizes hx.row
  unfold Share.macs
  step with share_fits_spec W sh k x h hk hx as ⟨b, hb⟩
  split
  swap; · rw [if_neg (mt hb.2 ‹_›)]; exact (spec_ok _).2 rfl
  have M := hb.1 ‹_›
  rw [if_pos M, M.1]
  step with Pairs.layer_spec as ⟨layer, hl⟩
  have ll : layer.val.val.length = parties x.profile := by
    rw [← hx.keys, ← layer_length x (bytes sh.record.kid.val), ← hl]; simp [keyList]
  step as ⟨c, hc⟩
  step with parties_spec W hx.row as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec U8) => bytes o.val = (List.range' x.profile.m.val x.profile.n.val).flatMap fun j =>
    keyMac (layerOf x (bytes sh.record.kid.val))[j]! sh.record sh.me.val j) ?_ fun o ho => by
      simp only [ct.open_slice, bind_tc_ok]; exact (spec_ok _).2 ho
  unfold Share.macs_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec U8) => x.profile.m.val ≤ i ∧ o.val.length ≤ 32 * i ∧ bytes o.val =
    (List.range' x.profile.m.val (i - x.profile.m.val)).flatMap fun j => keyMac (layerOf x (bytes sh.record.kid.val))[j]! sh.record sh.me.val j)
    _ _ _ _ (by omega) (by simp) ?_ ?_
  · rintro j it it' o hj e ⟨h0, h1, h2⟩
    simp only [Share.macs_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step with mac_spec W a _ _ _ _ _ key_label as ⟨u, hu⟩
    step with extend_spec o u.to_slice (by simp; omega) as ⟨y, hy⟩
    refine ⟨_, rfl, by omega, by simp [hy]; omega, ?_⟩
    rw [hy, bytes_append, h2, show j.val + 1 - x.profile.m.val = j.val - x.profile.m.val + 1 by omega, List.range'_concat, List.flatMap_append,
      List.flatMap_singleton, to_slice_val, hu, ha, key_get hl, show x.profile.m.val + 1 * (j.val - x.profile.m.val) = j.val by omega]
    rfl
  · rintro it it' o e ⟨-, -, h2⟩
    simp only [Share.macs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show n.val - x.profile.m.val = x.profile.n.val by omega] at h2⟩
theorem stored_length {sh : Share} (h : FitShare sh) : (storedShare sh).length = 4806 + vectorSize sh.record.profile := by
  simp [storedShare, groupBytes_length h.record.group.1, vectorBytes_length (vecs h)]; omega
theorem share_encode_spec (W : Words64) (sh : Share) (h : FitShare sh) : Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ := by
  have := umax W; have z := size_le h.record.row
  unfold Share.encode
  step with stored_bytes_spec W h.record.row as ⟨n, hn⟩
  have lv := vectorBytes_length (vecs h)
  unfold vectorSize at hn lv
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with group_encode_on W _ (h.record.group.1.mono h.record.group.1.row.toTabled) as ⟨g, hg, lg⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 m) g.deref (by simp) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h1
  step with alloc.vec.Vec.push_spec x1 _ (by rw [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 sh.record.tie.to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  step with extend_spec x3 sh.own.to_slice (by simp [h3, h2, h1]; omega) as ⟨x4, h4⟩
  step with extend_spec x4 sh.bound.to_slice (by simp [h4, h3, h2, h1]; omega) as ⟨x5, h5⟩
  step with vectors_spec W sh h.record.row (vecs h) as ⟨v, hv⟩
  rw [← hv, bytes_length] at lv
  step with extend_spec x5 v.val.deref (by simp [h5, h4, h3, h2, h1]; omega) as ⟨x6, h6⟩
  rw [h6, h5, h4, h3, h2, h1, storedShare, ← Setup.byte_cast, ← hg, ← hv]
  simp

theorem of_spec [X : Ext] {aes} (A : Standard X aes) (base : frazil.key.Share) (k x) (fresh : Array U8 32#usize) (hk : Fit k) (hx : FitPairs x)
    (hb : ShareOn Listed base) (hs : Serves k.terms base.group.profile) : Share.of base k x fresh ⦃ r =>
      Matches (fun sh g => Formed aes base k x (bytes fresh.val) g sh) r (claimed x.profile (tie x) (groupBytes base.group)) ⦄ := by
  have W := A.words
  unfold Share.of
  step with Pairs.own_tie_spec as ⟨t, ht⟩
  simp only [frazil.key.Share.impl.group, bind_tc_ok]
  step with group_encode_on W _ (hb.group.mono hb.group.row.toTabled) as ⟨g, hg, _⟩
  step with claim_spec W as ⟨y, hy⟩
  rw [ht, deref_val, hg] at hy
  generalize e : claimed _ _ _ = z at hy
  rcases y with r | a <;> rcases z with a' | r' <;> cases hy
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches]
  have R := claimed_ok e
  have eg : r.group = base.group := group_inj (read_of R.1.group.1) (read_of hb.group) R.2.2.2
  have ep : base.group.profile = r.profile.inner := eg ▸ R.1.group.2
  have sl := inner_slots W R.1.row
  have V := hb.vectors
  have ln := hb.group.row.lanes_le
  rw [← hb.group.row.stored, ← V.lane.1] at ln
  simp only [core.result.Result.Insts.CoreOpsTry.branch, frazil.key.Share.points, bind_tc_ok, uncurry_apply_pair]
  step with (draws_holds X aes A k hk.seeded).1 r.kid as ⟨locks, ll, hl⟩
  step as ⟨s1, hs1⟩
  · simp only [Slice.length, deref_val]; exact ln.1.trans_lt' (by decide)
  have cl : alloc.vec.CloneVec.clone core.clone.CloneU32 s1 = ok s1 := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := s1.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  rw [cl, bind_tc_ok]
  step with alloc.slice.Slice.to_vec_spec (core.clone.CloneallocvecVec core.clone.CloneU64) base.ring.deref (fun v _ => by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]) as ⟨ring, hr⟩
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU64 base.gamma.deref (fun _ _ => rfl) as ⟨gamma, hγ⟩
  obtain rfl : base.ring = ring := alloc.vec.Vec.ext _ _ (by rw [← deref_val, hr]; rfl)
  obtain rfl : base.gamma = gamma := alloc.vec.Vec.ext _ _ (by rw [← deref_val, hγ]; rfl)
  have l0 : base.lanes.val[0]? = some s1 := by rw [hs1, List.getElem?_eq_getElem (by omega)]; simp
  have fit : Vecs r.profile s1.val base.gamma.val base.ring.val locks.val :=
    ⟨⟨V.lane.2 s1 (List.mem_of_getElem? l0), V.gamma⟩, ⟨by rw [V.ring.1, ep, sl], ep ▸ V.ring.2⟩, by rw [ll, hs.2.2, ep, sl], fun y hy => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      exact Has.self (hl i y hi)⟩
  step with vectors_spec W ⟨r, k.me, _, s1, base.ring, base.gamma, locks, _⟩ R.1.row fit as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, Setup.full_index_mut]
  step with oracle_spec "frazil-outside/own" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, G⟩
  step with squeeze_array st _ G as ⟨st', y, hy, _⟩
  step with bound_spec W ⟨r, k.me, _, s1, base.ring, base.gamma, locks, _⟩ k x R.1.row fit hk hx as ⟨d, hd⟩
  refine ⟨⟨⟨R.1, ?_, fit.key, fit.ring, fit.locks⟩, rfl, rfl, hd⟩, ⟨l0, rfl, rfl⟩, hl, ?_⟩
  · have := hk.me
    rwa [hs.1, ep, (Rows.inner_eq R.1.row).2.1] at this
  · rw [hy, ← Setup.byte_cast]
    simp [joined, parts, Array.make, hv, vectorBytes]

end Refine.OutsideTables.Proof.Keys
