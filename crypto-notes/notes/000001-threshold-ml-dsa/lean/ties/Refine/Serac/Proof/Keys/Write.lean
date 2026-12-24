import Refine.Serac.Statement.Keys
import Refine.Serac.Proof.Profile
import Refine.NunatakCores.Proof.Keys
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Sealed.Process
/-! # Lengths, and the writers of groups and shares -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open serac.key (Group Share Place)
open Refine.NunatakCores (polyBytes bytesF bytesK publicKey deg Serves)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix used matrixOf read)
open Refine.NunatakCores.Proof.Keys (umax pack_length slots_val polyBytes_length bytesF_length bytesK_length push_byte full_slice append_loop grown publicKey_length publicKey_take reds polyBytes_flat matrix_eq)
variable {p : Profile}

namespace Keys
theorem poly_val : key.POLY.val = 736 := by unfold key.POLY; rfl
theorem words_val : key.WORDS.val = 24 := by unfold key.WORDS; rfl
theorem gamma_val : deposits.GAMMA.val = 128 := by unfold deposits.GAMMA; rfl
@[step] theorem group_bytes_spec : key.GROUP_BYTES ⦃ r => r.val = 4645 ⦄ := by
  unfold key.GROUP_BYTES
  have := poly_val
  have := @usize_big
  step*
theorem deg_le (h : Row p) : 2 ≤ deg p.cores ∧ deg p.cores ≤ 8 := by
  rcases h.cores.degree.1 with e | e | e <;> omega
theorem tagged_le (h : Row p) : tagged p ≤ 25 := by
  have := h.sizes; unfold tagged; split <;> omega
theorem put_polys_spec (W : Words64) (out : alloc.vec.Vec U8) (v : Slice Mldsa.Poly) (h : AllRed v.val v.val.length)
    (ho : out.val.length + 736 * v.val.length < 2 ^ 60) : key.put_polys out v ⦃ r => bytes r.val = bytes out.val ++ polyBytes v.val ⦄ :=
  NunatakCores.Proof.Keys.put_polys_spec W out v h ho
theorem put_fs_spec (W : Words64) (out : alloc.vec.Vec U8) (v : Slice seed_engine.fq.F) (h : RedF v.val)
    (ho : out.val.length + 32 * v.val.length < 2 ^ 60) : key.put_fs out v ⦃ r => bytes r.val = bytes out.val ++ bytesF v.val ⦄ :=
  NunatakCores.Proof.Keys.put_fs_spec W out v h ho
theorem put_ks_spec (W : Words64) (out : alloc.vec.Vec U8) (v : Slice seed_engine.k.K)
    (ho : out.val.length + 32 * v.val.length < 2 ^ 60) : key.put_ks out v ⦃ r => bytes r.val = bytes out.val ++ bytesK v.val ⦄ :=
  NunatakCores.Proof.Keys.put_ks_spec W out v ho
theorem low_same {l : List U64} {n : ℕ} (h : ∀ x ∈ l, x.val < 2 ^ n) : (nats l).map (· % 2 ^ n) = nats l := by
  rw [nats, List.map_map]; exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)
theorem redP_lt {l : List U64} (h : RedP l) : ∀ x ∈ l, x.val < 2 ^ 49 := fun x hx => (h x hx).trans (by decide)
theorem rings_length {v : List (alloc.vec.Vec U64)} {m : ℕ} (h : ∀ x ∈ v, x.val.length = m * 1280) :
    (v.flatMap fun x => pack 17 (nats x.val)).length = v.length * (m * 2720) := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => m * 2720) fun x hx => by rw [pack_length, nats_length, h x hx]; omega]
  simp
theorem put_rings_spec (W : Words64) (v : alloc.vec.Vec (alloc.vec.Vec U64)) (out : alloc.vec.Vec U8) {m : ℕ} (hm : m ≤ 8)
    (h : ∀ x ∈ v.val, x.val.length = m * 1280 ∧ Under 17 x.val) (ho : out.val.length + 21760 * v.val.length < 2 ^ 60) :
    Share.put_vectors_loop ⟨0#usize, v.len⟩ v out ⦃ r => bytes r.val = bytes out.val ++ v.val.flatMap fun x => pack 17 (nats x.val) ⦄ := by
  unfold Share.put_vectors_loop
  refine append_loop v.slice _ 21760 out _ (fun x hx => by rw [pack_length, nats_length, (h x hx).1]; omega) ho ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := hi
    simp only [Share.put_vectors_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    obtain ⟨l, u⟩ := h a (ha ▸ List.getElem_mem _)
    step with put_wide_spec W x a.deref 17#usize hx (by rw [deref_val]; omega) (by simp) as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, deref_val, low_same u, ha, ← getElem!_pos v.val _ hi]; rfl
  · intro it it' x e
    simp only [Share.put_vectors_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem each_spec (n : Usize) : lift (UScalar.cast_fromBool .Usize (n > 0#usize)) ⦃ r => r.val = min 1 n.val ⦄ := by
  simp only [lift, spec_ok, UScalar.cast_fromBool_val_eq]
  by_cases c : n > 0#usize <;> simp only [c, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> scalar_tac
theorem rho_length {g : Group} (h : FitGroup g) : (rho g).length = 32 := by simp [rho, h.pk.1]
end Keys
open Keys

@[step] theorem tagged_spec (_ : Row p) : key.tagged p ⦃ r => r.val = tagged p ⦄ := by
  unfold key.tagged tagged
  step as ⟨b, hb⟩
  split
  · rw [if_pos (hb.1 ‹_›), spec_ok]
  · rw [if_neg (mt hb.2 ‹_›), spec_ok]; rfl
theorem vectorBytes_le (h : Row p) : vectorBytes p < 2 ^ 20 := by
  have := h.sizes
  have := tagged_le h
  have := Nat.mul_le_mul (show slots p ≤ 9 by omega) (Nat.mul_le_mul_right 2720 (deg_le h).2)
  rw [vectorBytes]; omega
@[step] theorem vector_bytes_spec (W : Words64) (h : Row p) : key.vector_bytes p ⦃ r => r.val = vectorBytes p ⦄ := by
  unfold key.vector_bytes seed_engine.wire.bytes
  have := umax W
  have := h.sizes
  have := tagged_le h
  have := deg_le h
  have := slots_val; have := poly_val; have := Keys.words_val; have := gamma_val; have := nonce_val
  step with NunatakCores.Proof.small_spec' h.cores as ⟨e, he⟩
  have he := he.2.1
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨i1, h1⟩
  have h1 : i1.val = deg p.cores * 2720 := by rw [he, nonce_val] at hi; omega
  have : p.cores.slots.val * i1.val ≤ 9 * (8 * 2720) := by
    rw [h1]; exact Nat.mul_le_mul (show slots p ≤ 9 by omega) (Nat.mul_le_mul_right 2720 (deg_le h).2)
  step as ⟨ring, hr⟩
  step with tagged_spec h as ⟨n, hn⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨k, hk⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with each_spec as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have h7 : i7.val = 280 := by omega
  have : i6.val * i7.val ≤ 280 := by rw [h7]; omega
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  have h10 : i10.val = 536 := by omega
  have : n.val * i10.val ≤ 25 * 536 := by rw [h10]; omega
  step as ⟨i11, h11⟩
  rw [h7] at h8; rw [h10] at h11
  step as ⟨i12, h12⟩
  step as ⟨i13, h13⟩
  step as ⟨r, hr'⟩
  rw [vectorBytes, ← hn, ← h1, ← hr]; omega
theorem vectors_length {sh : Share} (h : FitShare sh) : (vectors sh).length = vectorBytes sh.group.profile := by
  simp only [vectors, List.length_append, polyBytes_length, bytesK_length, bytesF_length h.tag.2.1, bytesF_length h.tags.2.1,
    bytesF_length h.sigmas.2, h.s1.1, h.s2.1, h.tag.1, h.tags.1, h.sigmas.1, h.tag.2.2, h.tags.2.2, vectorBytes,
    rings_length fun x hx => (h.ring.2 x hx).1, h.ring.1, pack_length, nats_length, h.gamma.1]
  ring
theorem groupBytes_length {g : Group} (h : FitGroup g) : (groupBytes g).length = 4645 := by
  simp [groupBytes, profileBytes_length, rho_length h, polyBytes_length]
theorem body_length {sh : Share} (h : FitShare sh) : (shareBody sh).length = 4743 + vectorBytes sh.group.profile := by
  simp [shareBody, groupBytes_length h.group, vectors_length h, Store.originBytes_length]; omega
theorem stored_length {sh : Share} (h : FitShare sh) : (storedShare sh).length = 4807 + vectorBytes sh.group.profile := by
  simp [storedShare, body_length h]; omega
theorem _root_.Refine.Serac.FitShare.with' {sh : Share} (f : FitShare sh) (o g k) : FitShare { sh with own := o, origin := g, keys := k } :=
  ⟨f.group, f.me, f.s1, f.s2, f.ring, f.gamma, f.tag, f.tags, f.sigmas⟩
@[step] theorem group_clone_spec (g : Group) : key.Group.Insts.CoreCloneClone.clone g ⦃ r => r = g ⦄ := by
  unfold Group.Insts.CoreCloneClone.clone
  obtain ⟨m, e, rfl⟩ := spec_imp_exists (Mldsa.matrix_clone_spec g.a)
  obtain ⟨t, e', ht⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 256#usize core.clone.CloneU32) g.t fun x _ => by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 x fun _ _ => rfl)
    exact e)
  simp only [profile.Profile.Insts.CoreCloneClone.clone, array_clone, vec_clone, e, e', bind_tc_ok, spec_ok, ← ht]
@[step] theorem group_encode_spec (W : Words64) (g : Group) (h : FitGroup g) : Group.encode g ⦃ r => bytes r.val = groupBytes g ⦄ := by
  unfold Group.encode
  have := umax W
  have := h.pk.1
  step as ⟨n, hn⟩
  step with encodeRow_spec h.row as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) a.to_slice (by simp; omega) as ⟨x1, h1⟩
  step with extend_spec x1 g.holders.to_slice (by simp [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 g.setup.to_slice (by simp [h2, h1]; omega) as ⟨x0, h0⟩
  step with extend_spec x0 g.kid.to_slice (by simp [h0, h2, h1]; omega) as ⟨x3, h3⟩
  step as ⟨s, hs, hs'⟩
  step with extend_spec x3 s (by simp [h3, h0, h2, h1, hs]; omega) as ⟨x4, h4⟩
  step with put_polys_spec W x4 g.t.to_slice (by simpa using h.t) (by simp [h4, h3, h0, h2, h1, hs]; omega) as ⟨r, hr⟩
  rw [hr, h4, h3, h0, h2, h1, hs, groupBytes, ← ha, rho]
  simp [bytes_take]
@[step] theorem put_vectors_spec (W : Words64) (sh : Share) (out : alloc.vec.Vec U8) (h : FitShare sh) (ho : out.val.length < 2 ^ 59) :
    Share.put_vectors sh out ⦃ r => bytes r.val = bytes out.val ++ vectors sh ⦄ := by
  unfold Share.put_vectors
  have := h.group.row.sizes
  have := tagged_le h.group.row
  have := h.s1.1; have := h.s2.1; have := h.tag.1; have := h.tag.2.2; have := h.tags.1; have := h.tags.2.2; have := h.sigmas.1
  have := h.ring.1; have := h.gamma.1
  have := Nat.mul_le_mul (show slots sh.group.profile ≤ 9 by omega) (Nat.mul_le_mul_right 2720 (deg_le h.group.row).2)
  step with put_polys_spec W out sh.s1.deref (by simpa [*] using h.s1.2) (by simp only [deref_val]; omega) as ⟨x1, h1⟩
  have l1 := grown h1
  rw [polyBytes_length, deref_val] at l1
  step with put_polys_spec W x1 sh.s2.deref (by simpa [*] using h.s2.2) (by simp only [deref_val]; omega) as ⟨x2, h2⟩
  have l2 := grown h2
  rw [polyBytes_length, deref_val] at l2
  step with put_rings_spec W sh.ring x2 (deg_le h.group.row).2 h.ring.2 (by omega) as ⟨y1, g1⟩
  have k1 := grown g1
  rw [rings_length fun x hx => (h.ring.2 x hx).1, h.ring.1] at k1
  step with put_wide_spec W y1 sh.gamma.deref 49#usize (by omega) (by rw [deref_val]; omega) (by simp) as ⟨y2, g2⟩
  rw [deref_val, low_same (redP_lt h.gamma.2)] at g2
  have k2 := grown g2
  rw [pack_length, nats_length] at k2
  change (do
    let out5 ← key.put_fs y2 sh.tag.1.deref
    let out6 ← key.put_ks out5 sh.tag.2.deref
    let out7 ← key.put_fs out6 sh.tags.1.deref
    let out8 ← key.put_ks out7 sh.tags.2.deref
    key.put_fs out8 sh.sigmas.deref) ⦃ _ ⦄
  step with put_fs_spec W y2 sh.tag.1.deref (by simpa using h.tag.2.1) (by simp only [deref_val]; omega) as ⟨x3, h3⟩
  have l3 := grown h3
  rw [deref_val, bytesF_length h.tag.2.1] at l3
  step with put_ks_spec W x3 sh.tag.2.deref (by simp only [deref_val]; omega) as ⟨x4, h4⟩
  have l4 := grown h4
  rw [deref_val, bytesK_length] at l4
  step with put_fs_spec W x4 sh.tags.1.deref (by simpa using h.tags.2.1) (by simp only [deref_val]; omega) as ⟨x5, h5⟩
  have l5 := grown h5
  rw [deref_val, bytesF_length h.tags.2.1] at l5
  step with put_ks_spec W x5 sh.tags.2.deref (by simp only [deref_val]; omega) as ⟨x6, h6⟩
  have l6 := grown h6
  rw [deref_val, bytesK_length] at l6
  step with put_fs_spec W x6 sh.sigmas.deref (by simpa using h.sigmas.2) (by simp only [deref_val]; omega) as ⟨x7, h7⟩
  rw [h7, h6, h5, h4, h3, g2, g1, h2, h1, vectors]
  simp only [deref_val, List.append_assoc]
@[step] theorem draw_own_spec (W : Words64) (sh : Share) (fresh : Array U8 32#usize) (h : FitShare sh) :
    Share.draw_own sh fresh ⦃ r => r = { sh with own := r.own } ∧ bytes r.own.val = ownKey (bytes fresh.val) sh ⦄ := by
  unfold Share.draw_own
  have := h.group.row.sizes
  have := h.me
  have full : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) sh.own () =
      ok (sh.own.to_slice, sh.own.from_slice) := by
    simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice,
      core.slice.index.SliceIndexRangeFullSlice.index_mut]
  step with vector_bytes_spec W h.group.row as ⟨n, _⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new,
    lift, bind_tc_ok, uncurry_apply_pair, full]
  step with put_vectors_spec W sh (alloc.vec.Vec.with_capacity U8 n) h (by simp) as ⟨v, hv⟩
  step with oracle_spec "serac/own" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨s, hs⟩
  step with squeeze_array s _ hs as ⟨s', y, hy, _⟩
  rw [hy, ownKey, push_byte sh.me (by omega)]
  simp [joined, parts, Array.make, hv]
@[step] theorem stored_bytes_spec (W : Words64) (sh : Share) (h : FitShare sh) : Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄ := by
  unfold Share.stored_bytes
  have := umax W
  have := vectorBytes_le h.group.row
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with vector_bytes_spec W h.group.row as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [stored_length h]; omega
@[step] theorem body_spec (W : Words64) (sh : Share) (h : FitShare sh) : Share.body sh ⦃ r => bytes r.val.val = shareBody sh ⦄ := by
  unfold Share.body
  have := umax W
  have := vectorBytes_le h.group.row
  have := h.group.row.sizes
  have := h.me
  step with stored_bytes_spec W sh h as ⟨n, _⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with group_encode_spec W _ h.group as ⟨g, hg⟩
  have lg : g.val.length = 4645 := by rw [← bytes_length, hg, groupBytes_length h.group]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) g.deref (by simp) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h1
  step with alloc.vec.Vec.push_spec x1 _ (by rw [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 sh.own.to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  have l3 : x3.val.length = 4678 := by simp [h3, h2, h1, lg]
  step with put_vectors_spec W sh x3 h (by omega) as ⟨x4, h4⟩
  have l4 := grown h4
  rw [vectors_length h] at l4
  have e : bytes x4.val = groupBytes sh.group ++ le 1 sh.me.val ++ bytes sh.own.val ++ vectors sh := by
    rw [h4, h3, h2, h1, push_byte _ (by omega), ← hg]; simp
  step with Store.origin_encode_spec sh.origin as ⟨o, ho⟩
  step with extend_spec x4 o.to_slice (by simp; omega) as ⟨r, hr⟩
  rw [hr, bytes_append, e, shareBody, ← ho]; simp
@[step] theorem share_encode_spec (W : Words64) (sh : Share) (h : FitShare sh) : Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ := by
  unfold Share.encode
  have := umax W
  have := vectorBytes_le h.group.row
  step with body_spec W sh h as ⟨x, hx⟩
  have lx : x.val.val.length = 4743 + vectorBytes sh.group.profile := by rw [← bytes_length, hx, body_length h]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with extend_spec x.val sh.keys.to_slice (by simp; omega) as ⟨r, hr⟩
  rw [hr, bytes_append, hx, storedShare]; simp
@[step] theorem bound_spec (W : Words64) (sh : Share) (s : Slice U8) (h : FitShare sh) :
    key.bound sh s ⦃ r => bytes r.val.val = boundOf sh (bytes s.val) ⦄ := by
  unfold key.bound
  step with body_spec W sh h as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with digest_spec "serac/keys" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  rw [ha, boundOf, ← hz]
  simp [joined, parts, Array.make]
@[step] theorem bind_spec (W : Words64) (sh : Share) (o) (s : Slice U8) (h : FitShare sh) :
    Share.bind sh o s ⦃ r => r = { sh with origin := o, keys := r.keys } ∧ bytes r.keys.val = boundOf r (bytes s.val) ⦄ := by
  unfold Share.bind
  step with bound_spec W { sh with origin := o } s (h.with' sh.own o sh.keys) as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice, Array.to_slice_mut]
  step as ⟨y, e⟩
  subst y
  rw [Array.from_slice_val _ _ (by simp), to_slice_val, hz]; rfl
theorem digest_either (W : Words64) (k : seed_engine.keys.Keys) (h : Either k) : seed_engine.keys.Keys.digest k ⦃ r => bytes r.val.val = Seal.delta k ⦄ :=
  ((Sealed.forms_holds W).1 k h).2.2.1
theorem delta_plain {k : seed_engine.keys.Keys} (h : k.«seal» = none) : Seal.delta k = sealOf k := by rw [Seal.delta, h]; rfl
theorem derive_own_spec (W : Words64) (sh : Share) (k : seed_engine.keys.Keys) (h : FitShare sh) :
    sealed.Share.derive_own sh k ⦃ r => r = { sh with own := r.own } ∧ bytes r.own.val = (sealedOwn sh k).getD (bytes sh.own.val) ⦄ := by
  have := h.group.row.sizes
  have := h.me
  unfold sealed.Share.derive_own
  step with vector_bytes_spec W h.group.row as ⟨n, _⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with put_vectors_spec W sh (alloc.vec.Vec.with_capacity U8 n) h (by simp) as ⟨x, hx⟩
  step with group_encode_spec W _ h.group as ⟨g, hg⟩
  step with digest_spec "serac/own-of" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  step with (Sealed.derives_holds k a).1 as ⟨o, ho⟩
  have ea : bytes a.val = digest "serac/own-of" (groupBytes sh.group ++ le 1 sh.me.val ++ vectors sh) := by
    rw [ha, ← hg, ← Deal.low_byte sh.me (by omega)]
    simp at hx
    simp [joined, parts, Array.make, hx]
  rw [sealedOwn, ← ea, ← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some own =>
    simp only [Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨y, e⟩
    subst y
    rw [Array.from_slice_val _ _ (by simp), to_slice_val]; rfl
theorem names_spec (sh : Share) (k : seed_engine.keys.Keys) :
    Share.names sh k ⦃ r => (r = true ↔ Suits sh k ∧ k.tag.digest.val = []) ⦄ := by
  unfold Share.names Suits
  simp only [sealed_eq, family_eq, family_empty, bind_tc_ok, decide_eq_true_eq]
  split
  swap
  · exact (spec_ok _).2 ⟨by simp, fun a => absurd a.1.2.2.2.2 ‹_›⟩
  split
  swap
  · exact (spec_ok _).2 ⟨by simp, fun a => absurd a.2 ‹_›⟩
  rename_i plain
  simp only [plain, and_true]
  step with fits_spec as ⟨b, hb⟩
  rw [array_eq, array_eq, ← hb]
  by_cases c : k.terms.holders = sh.group.holders <;> by_cases d : k.«name» = sh.group.setup <;> split_ifs <;> simp_all
@[step] theorem share_fits_spec (W : Words64) (sh : Share) (k : seed_engine.keys.Keys) (f : FitShare sh) (h : Either k) :
    Share.fits sh k ⦃ r => (r = true ↔ HasAdmitted sh k) ⦄ := by
  unfold Share.fits HasAdmitted
  step with names_spec as ⟨b, hb⟩
  rw [and_iff_left h.fit.tag.1] at hb
  split
  · simp only [full_slice, bind_tc_ok]
    step with digest_either W k h as ⟨z, hz⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
    step with bound_spec W sh z.val.to_slice f as ⟨y, hy⟩
    step with same_spec as ⟨r, hr⟩
    rw [hr, ← hz, ← hb, to_slice_val, to_slice_val, ← bytes_inj, hy]; simp [‹b = true›]
  · simp [← hb, *]
theorem off_family (sh : Share) (k : seed_engine.keys.Keys) (h : k.tag.digest.val ≠ []) :
    Share.fits sh k = ok false ∧ Share.report sh k = ok none := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (names_spec sh k)
  obtain rfl : b = false := Bool.eq_false_iff.2 fun c => h (hb.1 c).2
  have f : Share.fits sh k = ok false := by unfold Share.fits; rw [e, bind_tc_ok]; rfl
  exact ⟨f, by unfold Share.report; rw [f, bind_tc_ok]; rfl⟩
theorem report_spec (W : Words64) (sh : Share) (k : seed_engine.keys.Keys) (f : FitShare sh) (h : Either k) :
    Share.report sh k ⦃ r => (r.isSome ↔ HasAdmitted sh k) ∧ ∀ x ∈ r, IsReport sh k x ⦄ := by
  unfold Share.report
  step with share_fits_spec W sh k f h as ⟨b, hb⟩
  split
  · step with encodeRow_spec f.group.row as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    step with Store.report_of_spec k sh.group.kid sh.group.tr a.to_slice sh.origin as ⟨r, hr⟩
    refine ⟨by simpa using hb.1 ‹_›, ?_⟩
    simp_all [IsReport]
  · simp [← hb, *]

end Refine.Serac.Proof
