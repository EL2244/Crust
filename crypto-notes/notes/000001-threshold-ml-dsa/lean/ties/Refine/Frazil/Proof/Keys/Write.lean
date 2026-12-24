import Refine.Frazil.Proof.Keys.Group
import Refine.Frazil.Proof.Families
/-! # New shares, their stored form, the test of keys and the layer keys -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.key (Group Share)
open frazil.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA power2Round)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Large (P RedP)

open Keys Residue
namespace Keys
/-- A loop that appends the bytes of each item. -/
theorem append_loop {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (f : T → Bytes) (m : ℕ) (out : alloc.vec.Vec U8)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (hf : ∀ x ∈ v.val, (f x).length ≤ m) (ho : out.val.length + m * v.val.length < 2 ^ 60)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8), i.val < v.val.length → nextOf it = ok (some i, it') → x.val.length < 2 ^ 60 →
      body (it, x) ⦃ r => ∃ y, r = .cont (it', y) ∧ bytes y.val = bytes x.val ++ f v.val[i.val]! ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, v.len⟩, out) ⦃ r => bytes r.val = bytes out.val ++ v.val.flatMap f ⦄ := by
  refine index_loop body (fun k x => bytes x.val = bytes out.val ++ (v.val.take k).flatMap f ∧ x.val.length ≤ out.val.length + m * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    have := Nat.mul_le_mul_left m hi.le
    refine spec_mono (hs i it it' x hi e (by omega)) ?_
    rintro _ ⟨y, rfl, hy⟩
    refine ⟨y, rfl, by rw [hy, h1, take_succ_flat f _ hi, List.append_assoc], ?_⟩
    have a := congrArg List.length hy
    have b := hf _ (List.getElem_mem hi)
    rw [bytes_length, List.length_append, bytes_length, getElem!_pos v.val _ hi] at a
    rw [Nat.mul_succ]; omega
  · rintro it it' x e ⟨h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, by simpa using h1⟩
theorem P_lt : P < 2 ^ 49 := by decide
theorem put_vectors_spec (W : Words64) (sh : Share) (out : alloc.vec.Vec U8) (row : Tabled sh.group.profile)
    (h : FitVectors sh.group.profile sh.lanes.val sh.ring.val sh.gamma.val) (ho : out.val.length < 2 ^ 40) :
    Share.put_vectors sh out ⦃ r => bytes r.val = bytes out.val ++ vectorBytes sh ⦄ := by
  unfold Share.put_vectors Share.put_vectors_loop0 Share.put_vectors_loop1
  obtain ⟨-, -, s9, l9, d8, h22⟩ := sizes row
  have pl := plane_le row
  have a := h.lane.1
  have b := h.ring.1
  have get {T : Type} [Inhabited T] {l : List T} {i : ℕ} (hi : i < l.length) : l[i]! ∈ l := by
    rw [getElem!_pos l i hi]; exact List.getElem_mem hi
  have L : ∀ x ∈ sh.lanes.val, (pack 23 (nats x.val)).length = 3680 := fun x hx => by rw [pack_length, nats_length, (h.lane.2 x hx).1]
  have R : ∀ x ∈ sh.ring.val, (pack (heldBits sh.group.profile) (nats x.val)).length = planeBytes sh.group.profile :=
    fun x hx => by rw [pack_length, nats_length, (h.ring.2 x hx).1, plane_eq]
  apply WP.spec_bind (append_loop sh.lanes (fun v => pack 23 (nats v.val)) 3680 out _ (fun x hx => (L x hx).le) (by omega) ?_ ?_)
  · intro x1 h1
    have l1 := grown h1
    rw [flat_length L] at l1
    apply WP.spec_bind (append_loop sh.ring (fun v => pack (heldBits sh.group.profile) (nats v.val)) 61952 x1 _
      (fun x hx => (R x hx).trans_le pl) (by omega) ?_ ?_)
    · intro x2 h2
      have l2 := grown h2
      have := Nat.mul_le_mul pl (b ▸ s9 : sh.ring.val.length ≤ 9)
      rw [flat_length R] at l2
      refine spec_mono (put_wide_spec W x2 sh.gamma.deref 49#usize (by omega) (by simp [h.gamma.1]) (by simp)) fun r hr => ?_
      rw [hr, h2, h1, deref_val, show (49#usize : Usize).val = 49 from rfl, map_mod (nats_lt fun x hx => (h.gamma.2 x hx).trans P_lt), vectorBytes]
      simp only [List.append_assoc]
    · intro i it it' x hi e hx
      simp only [Share.put_vectors_loop1.body, e, bind_tc_ok]
      step with vec_at as ⟨v, hv⟩
      obtain ⟨-, -, -, -, -, -, held, -⟩ := numbers' W _ row
      step with held as ⟨w, hw⟩
      have fit := h.ring.2 _ (get hi)
      step with put_wide_spec W x v.deref w hx (by rw [deref_val, hv, fit.1]; omega) (by omega) as ⟨y, hy⟩
      exact ⟨y, rfl, by rw [hy, deref_val, hw, hv, map_mod (nats_lt fit.2)]⟩
    · intro it it' x e
      simp only [Share.put_vectors_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · intro i it it' x hi e hx
    simp only [Share.put_vectors_loop0.body, e, bind_tc_ok]
    step with vec_at as ⟨v, hv⟩
    have fit := h.lane.2 _ (get hi)
    step with put_values_spec W x v.deref 23#usize hx (by rw [deref_val, hv, fit.1]; omega) (by simp)
      (fun y hy => (fit.2 y (by simpa [hv] using hy)).trans (by decide)) as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, deref_val, hv]⟩
  · intro it it' x e
    simp only [Share.put_vectors_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem stored_length {R} {sh : Share} (h : ShareOn R sh) : (storedShare sh).length = 4742 + vectorSize sh.group.profile := by
  simp [storedShare, groupBytes_length h.group, vectorBytes_length h.vectors]; omega
theorem me_lt {k : seed_engine.keys.Keys} (h : Fit k) : k.me.val < 31 := h.me.trans_le h.valid.2.2.1
theorem me_lt' {on} {k : seed_engine.keys.Keys} (h : FitBy on k) : k.me.val < 31 := h.me.trans_le h.valid.2.2.1
theorem either_lt {on} {k : seed_engine.keys.Keys} (h : EitherBy on k) : k.me.val < 31 := h.me.trans_le h.valid.2.2.1
end Keys

theorem bound_spec (W : Words64) {on} (sh : Share) (k : seed_engine.keys.Keys) (h : GroupOn Tabled sh.group)
    (hv : FitVectors sh.group.profile sh.lanes.val sh.ring.val sh.gamma.val) (hk : EitherBy on k) :
    key.bound sh k ⦃ r => bytes r.val = keysDigest sh k ⦄ := by
  unfold key.bound
  have := either_lt hk
  have := umax W
  have := vectorSize_le h.row
  step with vector_bytes_spec W _ h.row as ⟨n, hn⟩
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with put_vectors_spec W sh (alloc.vec.Vec.with_capacity U8 m) h.row hv (by simp) as ⟨x, hx⟩
  step with group_encode_on W _ h as ⟨v, hg, _⟩
  simp only [with_capacity_val, bytes_nil, List.nil_append] at hx
  have me : k.me.val < 256 := by omega
  rw [keys_sealed, bind_tc_ok, keysDigest, keysInput, keptOf]
  split
  · step with kept_spec W hk ‹_› as ⟨z, hz⟩
    refine spec_mono (digest_spec "frazil/keys" _ ⟨by decide +kernel, by decide +kernel⟩) fun a ha => ?_
    rw [ha, ← hz, ← hg, ← hx, push_byte _ me]
    simp [joined, parts, Array.make]
  · step with Store.encode_spec' W k (hk.plain (Option.not_isSome_iff_eq_none.1 ‹_›)) as ⟨z, hz⟩
    refine spec_mono (digest_spec "frazil/keys" _ ⟨by decide +kernel, by decide +kernel⟩) fun a ha => ?_
    rw [ha, ← hz, ← hg, ← hx, push_byte _ me]
    simp [joined, parts, Array.make]
theorem share_new_on (W : Words64) (g : Group) (on) (k : seed_engine.keys.Keys) (lane : alloc.vec.Vec (alloc.vec.Vec U32))
    (ring : alloc.vec.Vec (alloc.vec.Vec U64)) (gamma : alloc.vec.Vec U64) (fresh : Array U8 32#usize) (h : GroupOn Tabled g) (hk : EitherBy on k)
    (hs : Serves k.terms g.profile) (hv : FitVectors g.profile lane.val ring.val gamma.val) :
    Share.new g k (lane, ring, gamma) fresh ⦃ sh =>
      ShareOn Tabled sh ∧ sh.group = g ∧ sh.me = k.me ∧ sh.lanes = lane ∧ sh.ring = ring ∧ sh.gamma = gamma ∧ bytes sh.keys.val = keysDigest sh k ∧
      bytes sh.own.val = drawnOwn sh (bytes fresh.val) ⦄ := by
  unfold Share.new
  have := either_lt hk
  rw [uncurry_apply_pair, uncurry_apply_pair]
  dsimp only
  rw [guarded_eq, bind_tc_ok]
  split
  · step with bound_spec W ⟨g, k.me, _, lane, ring, gamma, _⟩ k h hv hk as ⟨d, hd⟩
    refine ⟨⟨h, by have := hk.me; rwa [hs.1] at this, hv⟩, hd, ?_⟩
    rw [drawnOwn, if_pos (of_decide_eq_true ‹_›)]
    simp [bytes]; rfl
  step with vector_bytes_spec W _ h.row as ⟨n, hn⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with put_vectors_spec W ⟨g, k.me, _, lane, ring, gamma, _⟩ (alloc.vec.Vec.with_capacity U8 n) h.row hv (by simp) as ⟨v, hv'⟩
  step with oracle_spec "frazil/own" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨s, hg⟩
  have e {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok (a.to_slice, a.from_slice) := by
    simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice, Array.to_slice_mut]
  rw [e]
  simp only [bind_tc_ok, uncurry_apply_pair]
  step with squeeze_array s _ hg as ⟨s', y, hy, _⟩
  step with bound_spec W ⟨g, k.me, _, lane, ring, gamma, _⟩ k h hv hk as ⟨d, hd⟩
  refine ⟨⟨h, by have := hk.me; rwa [hs.1] at this, hv⟩, hd, ?_⟩
  rw [drawnOwn, if_neg (by simpa using ‹¬ decide (Guarded g.profile) = true›), hy, push_byte k.me (by omega)]
  simp only [with_capacity_val, bytes_nil, List.nil_append] at hv'
  simp [joined, parts, Array.make, hv', vectorBytes]
@[step] theorem share_new_spec (W : Words64) (g : Group) (k : seed_engine.keys.Keys) (lane : alloc.vec.Vec (alloc.vec.Vec U32))
    (ring : alloc.vec.Vec (alloc.vec.Vec U64)) (gamma : alloc.vec.Vec U64) (fresh : Array U8 32#usize) (h : FitGroup g) (hk : Fit k)
    (hs : Serves k.terms g.profile) (hv : FitVectors g.profile lane.val ring.val gamma.val) :
    Share.new g k (lane, ring, gamma) fresh ⦃ sh =>
      FitShare sh ∧ sh.group = g ∧ sh.me = k.me ∧ sh.lanes = lane ∧ sh.ring = ring ∧ sh.gamma = gamma ∧ bytes sh.keys.val = keysDigest sh k ∧
      bytes sh.own.val = drawnOwn sh (bytes fresh.val) ⦄ :=
  spec_mono (share_new_on W g none k lane ring gamma fresh (h.mono h.row.toTabled) hk.eitherBy hs hv) fun _ e => ⟨e.1.mono (e.2.1 ▸ h.row), e.2⟩
@[step] theorem stored_bytes_spec (W : Words64) (sh : Share) (h : ShareOn Tabled sh) :
    Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄ := by
  unfold Share.stored_bytes
  have := umax W
  have := vectorSize_le h.group.row
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with vector_bytes_spec W _ h.group.row as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [stored_length h]; omega
@[step] theorem share_encode_spec (W : Words64) (sh : Share) (h : ShareOn Tabled sh) :
    Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ := by
  unfold Share.encode
  have := umax W
  have := vectorSize_le h.group.row
  have := (sizes h.group.row).1
  have := h.me
  step with stored_bytes_spec W sh h as ⟨n, hn⟩
  rw [stored_length h] at hn
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with group_encode_on W _ h.group as ⟨g, hg, lg⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 m) g.deref (by simp) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h1
  step with alloc.vec.Vec.push_spec x1 _ (by rw [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 sh.own.to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  step with extend_spec x3 sh.keys.to_slice (by simp [h3, h2, h1]; omega) as ⟨x4, h4⟩
  have l4 : x4.val.length = 4742 := by simp [h4, h3, h2, h1, lg]
  step with put_vectors_spec W sh x4 h.group.row h.vectors (by omega) as ⟨x5, h5⟩
  rw [h5, h4, h3, h2, h1, storedShare, push_byte _ (by omega), ← hg]
  simp
/-- Keys on all sets lie on the family of a profile that they serve, if all its sets have seeds. -/
theorem onFamily_either (p : Profile) (k : seed_engine.keys.Keys) (hk : Either k) : OnFamily k p ↔ p.seeds = .All ∧ Serves k.terms p := by
  unfold OnFamily familyTag
  rw [show k.tag.digest.val = [] from hk.fit.tag.1]
  split_ifs <;> simp [*]
theorem onFamily_iff (p : Profile) (k : seed_engine.keys.Keys) (hk : Fit k) : OnFamily k p ↔ p.seeds = .All ∧ Serves k.terms p :=
  onFamily_either p k hk.either
theorem fits_keys_spec (p : Profile) (k : seed_engine.keys.Keys) (hk : Fit k) :
    Profile.fits_keys p k ⦃ r => (r = true ↔ p.seeds = .All ∧ Serves k.terms p) ⦄ :=
  spec_mono (fits_keys_on p k) fun _ e => e.trans (onFamily_iff p k hk)
theorem share_fits_on (W : Words64) (sh : Share) (on) (k : seed_engine.keys.Keys) (h : ShareOn Tabled sh) (hk : EitherBy on k) :
    Share.fits sh k ⦃ r => (r = true ↔ OnFamily k sh.group.profile ∧ MadeOn sh k) ⦄ := by
  have rest : (do
      let b ← Profile.fits_keys sh.group.profile k
      let names : Bool ← if b then (do
          let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 k.terms.holders sh.group.holders
          if b then core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 k.name sh.group.setup else ok false) else ok false
      if names then
        if k.me = sh.me then do
          let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) sh.keys ()
          let a ← key.bound sh k
          let s1 ← lift (Array.to_slice a)
          seed_engine.hash.same s s1
        else ok false
      else ok false) ⦃ r => (r = true ↔ OnFamily k sh.group.profile ∧ k.terms.holders = sh.group.holders ∧
        k.«name» = sh.group.setup ∧ k.me = sh.me ∧ bytes sh.keys.val = keysDigest sh k) ⦄ := by
    step with fits_keys_on _ k as ⟨b, hb⟩
    rw [array_eq, array_eq, ← hb]
    by_cases c1 : b = true <;> by_cases c2 : k.terms.holders = sh.group.holders <;> by_cases c3 : k.«name» = sh.group.setup <;>
      by_cases c4 : k.me = sh.me <;> simp only [c1, c2, c3, c4, decide_true, decide_false, bind_tc_ok, if_true, if_false, spec_ok,
        Bool.false_eq_true, false_and, and_false, true_and, full_slice, lift]
    step with bound_spec W sh k h.group h.vectors hk as ⟨d, hd⟩
    refine spec_mono (same_spec _ _) fun r hr => ?_
    rw [hr, to_slice_val, to_slice_val, ← hd]
    exact ⟨fun e => by rw [e], fun e => bytes_injective e⟩
  unfold Share.fits MadeOn
  rw [guarded_eq, keys_sealed, bind_tc_ok, bind_tc_ok]
  split
  · rename_i c
    refine (spec_ok _).2 ⟨nofun, fun m => absurd c ?_⟩
    rw [← Bool.eq_iff_iff.2 (decide_eq_true_iff.trans m.2.2.2.2.2.2.1)]; simp
  have g : Guarded sh.group.profile ↔ k.«seal».isSome := by
    rw [← decide_eq_true_iff (p := Guarded _), ← Bool.eq_iff_iff]; exact not_not.1 fun c => ‹¬ _› (bne_iff_ne.2 c)
  rw [bind_tc_ok]
  split
  · rw [full_slice, bind_tc_ok]
    dsimp only
    rw [show lift (Array.to_slice (Array.repeat 32#usize 0#u8)) = ok _ from rfl, bind_tc_ok]
    refine spec_bind (same_spec _ _) fun z hz => ?_
    have hz : z = true ↔ bytes sh.own.val = List.replicate 32 0 := by
      rw [hz, to_slice_val, to_slice_val, ← bytes_inj]; simp [bytes]; rfl
    split
    · exact spec_mono rest fun r e => e.trans ⟨fun x => ⟨x.1, x.1.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, g, fun _ => hz.1 ‹_›⟩,
        fun x => ⟨x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩⟩
    · exact (spec_ok _).2 ⟨nofun, fun x => absurd (hz.2 (x.2.2.2.2.2.2.2 ‹_›)) ‹_›⟩
  · exact spec_mono rest fun r e => e.trans ⟨fun x => ⟨x.1, x.1.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, g, fun c => absurd c ‹_›⟩,
      fun x => ⟨x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩⟩
@[step] theorem share_fits_spec (W : Words64) (sh : Share) (k : seed_engine.keys.Keys) (h : FitShare sh) (hk : Fit k) :
    Share.fits sh k ⦃ r => (r = true ↔ MadeOn sh k) ⦄ :=
  spec_mono (share_fits_on W sh none k (h.mono h.group.row.toTabled) hk.eitherBy) fun _ e =>
    e.trans (and_iff_right_of_imp fun m => (onFamily_iff _ k hk).2 ⟨h.group.row.all, m.1⟩)
theorem layer_on (on) (k : seed_engine.keys.Keys) (kid : Array U8 64#usize) (hk : EitherBy on k) :
    key.layer k kid ⦃ r => keyList r.val = layerKeys k (bytes kid.val) ⦄ := by
  unfold key.layer key.layer_loop
  have := either_lt hk
  have n31 := hk.valid.2.2.1
  step with Store.zero_keys as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have lv : v.val.length = k.terms.n.val := by simp [hv]
  refine index_loop _ (fun i (x : zeroize.Zeroizing (alloc.vec.Vec (Array U8 32#usize))) => keyList x.val =
    (List.range k.terms.n.val).map fun l => if i ≤ l ∨ l = k.me.val then List.replicate 32 0 else read (tape k l "frazil/layer" (bytes kid.val)) 0 32)
    _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [keyList, hv, bytes]; exact .inr rfl
  · intro l it it' x hl e hx
    have hl : l.val < k.terms.n.val := by simpa [lv] using hl
    have lx : x.val.val.length = k.terms.n.val := by simpa [keyList] using congrArg List.length hx
    simp only [key.layer_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
      Array.to_slice_mut]
    split
    · have ne : l ≠ k.me := by scalar_tac
      step as ⟨a, back, ha, hb⟩
      step with pair_spec k l "frazil/layer" _ a.to_slice ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by omega) (by omega)
        (by rw [hk.pairs]; exact hl) ne hk.marked as ⟨y, hy⟩
      have ly : y.val.length = 32 := by simpa [Mldsa.read] using congrArg List.length hy
      refine ⟨_, rfl, ?_⟩
      rw [keyList, hb, alloc.vec.Vec.set_val_eq, List.map_set, ← keyList, hx, Array.from_slice_val _ _ ly, hy]
      refine List.ext_getElem (by simp) fun j a b => ?_
      have ne' : l.val ≠ k.me.val := fun c => ne (UScalar.eq_of_val_eq c)
      rw [List.getElem_set]
      split
      · subst j; simp [ne', joined, parts, Array.make]
      · simp only [List.getElem_map, List.getElem_range]
        exact if_congr (by omega) rfl rfl
    · have : l.val = k.me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun j _ => if_congr (by omega) rfl rfl)⟩
  · intro it it' x e hx
    simp only [key.layer_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨x, rfl, hx.trans (List.map_congr_left fun j hj => if_congr ?_ rfl rfl)⟩
    have := List.mem_range.1 hj
    simp [lv]; omega
@[step] theorem layer_spec (_ : Words64) (k : seed_engine.keys.Keys) (kid : Array U8 64#usize) (hk : Fit k) :
    key.layer k kid ⦃ r => keyList r.val = layerKeys k (bytes kid.val) ⦄ := layer_on none k kid hk.eitherBy
theorem share_digest_spec (W : Words64) (sh : Share) (h : ShareOn Tabled sh) : Share.digest sh ⦃ r => bytes r.val.val = shareDigest sh ⦄ := by
  unfold Share.digest
  have := umax W
  have := vectorSize_le h.group.row
  have := (sizes h.group.row).1
  have := h.me
  step with vector_bytes_spec W _ h.group.row as ⟨n, hn⟩
  step as ⟨m, hm⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with put_vectors_spec W sh (alloc.vec.Vec.with_capacity U8 m) h.group.row h.vectors (by simp) as ⟨x, hx⟩
  step with group_encode_on W _ h.group as ⟨v, hg, _⟩
  simp only [with_capacity_val, bytes_nil, List.nil_append] at hx
  step with digest_spec "frazil/share" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  rw [ha, shareDigest, ← hg, ← hx, push_byte _ (by omega)]
  simp [joined, parts, Array.make]
theorem own_spec (W : Words64) (sh : Share) (h : ShareOn Tabled sh) (k : seed_engine.keys.Keys) : sealed.own sh k ⦃ r => r.map ownBytes = ownOf sh k ⦄ := by
  unfold sealed.own ownOf
  rw [keys_sealed, bind_tc_ok]
  rcases e : k.«seal» with _ | s
  · simp
  simp only [Option.isSome_some, if_true, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_slice]
  step with share_digest_spec W sh h as ⟨z, hz⟩
  step as ⟨x, hx⟩
  generalize ed : (Array.repeat 64#usize 0#u8).from_slice x = d
  have hd : bytes d.val = shareDigest sh := by rw [← ed, hx, Array.from_slice_val _ _ (by simp), to_slice_val, hz]
  step with engine_own k d as ⟨o, ho⟩
  rw [e] at ho
  obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 ho
  rw [branch_some, bind_tc_ok]
  dsimp only
  step as ⟨u, hu⟩
  rw [Option.map_some, Option.map_some, ownBytes, hd, hu, Array.from_slice_val _ _ (by simp), to_slice_val, hy, hd]

end Refine.Frazil.Proof
