import Refine.NunatakCores.Proof.Keys.Base
import Refine.SeedEngine.Proof.Ended
import Refine.SeedEngine.Proof.Sealed.Form
/-! # Slots of transforms, and the writers of groups and shares -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys Residue
namespace Keys
theorem slot_list (a : Vector Rq 5) (b : Vector Rq 6) (s i : ℕ) (hi : i < 11) :
    ((a.toList ++ b.toList).map fun p => (p[s]!).val)[i]! = (if i < 5 then (a[i]!)[s]! else (b[i - 5]!)[s]!).val := by
  interval_cases i <;> simp
theorem slotF_eq (a : Vector Rq 5) (b : Vector Rq 6) (s : ℕ) :
    slotF a b s = ∑ i ∈ Finset.range 11, inF (if i < 5 then (a[i]!)[s]! else (b[i - 5]!)[s]!) * genF ^ i := by
  rw [slotF, fOf_eq, show ((a.toList ++ b.toList).map fun p => (p[s]!).val).length = 11 by simp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [slot_list a b s i (Finset.mem_range.1 hi), ← inF_nat, ZMod.natCast_zmod_val]
theorem vq_cell {v : List Mldsa.Poly} {n i s : ℕ} (h : AllRed v n) (hi : i < n) (hs : s < 256) : IsQ (v[i]!).val[s]! ((vq v n)[i]!)[s]! := by
  refine ⟨h.2 i hi s hs, ?_⟩
  rw [getElem!_pos (vq v n) i hi, Mldsa.vq_getElem v n i hi, getElem!_pos (Mldsa.rq _) s hs, Mldsa.rq, Vector.getElem_ofFn]; rfl
theorem slot_cells (a b : Slice Mldsa.Poly) (s : Usize) (ha : AllRed a.val 5) (hb : AllRed b.val 6) (hs : s.val < 256) :
    key.slot a b s ⦃ r => ∀ i < 11, IsQ r.val[i]! (if i < 5 then ((vq a.val 5)[i]!)[s.val]! else ((vq b.val 6)[i - 5]!)[s.val]!) ⦄ := by
  unfold key.slot key.slot_loop0 key.slot_loop1
  have l5 := ha.1
  have l6 := hb.1
  apply WP.spec_bind (fill_with _ id id (fun i v => v = (a.val[i]!).val[s.val]!) 0 5#usize _ (by simp) ?_ ?_)
  · rintro x ⟨_, rfl, h1, -⟩
    refine WP.spec_bind (fill_with _ id id (fun i v => v = (b.val[i]!).val[s.val]!) 5 6#usize x (by simp) ?_ ?_) ?_
    · intro i it it' y hi e
      have hi : i.val < 6 := by simpa using hi
      simp only [key.slot_loop1.body, e, bind_tc_ok, id]
      step with slice_at_spec as ⟨p, hp⟩
      step with at_spec as ⟨v, hv⟩
      step as ⟨j, hj⟩
      step as ⟨z, hz⟩
      exact ⟨j, v, hj, by rw [hv, hp], by rw [hz]⟩
    · intro it it' y e
      simp only [key.slot_loop1.body, e, bind_tc_ok, id]
      exact (spec_ok _).2 rfl
    · rintro y ⟨_, rfl, h2, h3⟩
      refine (spec_ok _).2 fun i hi => ?_
      split
      · rw [h3 i (by omega), ← Nat.zero_add i, h1 i (by simpa), Nat.zero_add]; exact vq_cell ha ‹_› hs
      · have := h2 (i - 5) (by simp; omega)
        rw [show 5 + (i - 5) = i by omega] at this
        rw [this]; exact vq_cell hb (by omega) hs
  · intro i it it' y hi e
    have hi : i.val < 5 := by simpa using hi
    simp only [key.slot_loop0.body, e, bind_tc_ok, id]
    step with slice_at_spec as ⟨p, hp⟩
    step with at_spec as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨i, v, by simp, by rw [hv, hp], by rw [hz]⟩
  · intro it it' y e
    simp only [key.slot_loop0.body, e, bind_tc_ok, id]
    exact (spec_ok _).2 rfl
theorem q_val : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
theorem scale_loop (x : seed_engine.fq.F) (c : ℕ → Fq) (h : ∀ i < 11, IsQ x.val[i]! (c i)) :
    key.scaled_loop0_loop0 ⟨0#usize, seed_engine.fq.DEGREE⟩ x ⦃ r => ∀ i < 11, IsQ r.val[i]! (c i * if i < 5 then 8 else -16) ⦄ := by
  unfold key.scaled_loop0_loop0
  have := degree_val
  refine spec_mono (fill_loop _ (fun i v => IsQ v (c i * if i < 5 then 8 else -16)) _ _ x (by simp) (by simp [this]) ?_ ?_) ?_
  · intro i it it' y _ hi e _ h2
    have hi : i.val < 11 := by omega
    simp only [key.scaled_loop0_loop0.body, e, bind_tc_ok]
    step with at_spec as ⟨v, hv⟩
    have hq := q_val
    apply WP.spec_bind (Pₘ := fun w : U32 => IsQ w (if i.val < 5 then 8 else -16))
    · split
      · rw [if_pos (by scalar_tac), spec_ok]; exact isQ_of_val (n := 8) rfl (by decide)
      · rw [if_neg (by scalar_tac)]
        step as ⟨w, hw⟩
        refine ⟨by omega, ?_⟩
        rw [res, hw, hq]; decide +kernel
    · intro w hw
      step with mulQ_spec v w (by rw [hv, h2 _ (.inr le_rfl)]; exact h _ hi) hw as ⟨u, hu⟩
      step as ⟨z, hz⟩
      exact ⟨u, hu, by rw [hz]⟩
  · intro it it' y e
    simp only [key.scaled_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · exact fun r hr i hi => hr.1 i (by simp) (by omega)
theorem push_byte (n : Usize) (h : n.val < 256) : le 1 n.val = [byte (UScalar.cast .U8 n)] := by
  rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show n.val < 2 ^ UScalarTy.U8.numBits from (by omega : _ < 2 ^ 8))]
theorem full_slice {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem take_succ_flat {α β : Type} [Inhabited α] (f : α → List β) (l : List α) {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).flatMap f = (l.take i).flatMap f ++ f l[i]! := by
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem h, getElem!_pos l i h]; simp
/-- A loop that appends the bytes of each item. -/
theorem append_loop {T : Type} [Inhabited T] (v : Slice T) (f : T → Bytes) (m : ℕ) (out : alloc.vec.Vec U8)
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
theorem red_poly {v : List Mldsa.Poly} (h : AllRed v v.length) {i : ℕ} (hi : i < v.length) : Red (v[i]!).val :=
  red_of fun j hj => h.2 i hi j (by have : (v[i]!).val.length = 256 := (v[i]!).property; omega)
theorem put_polys_spec (W : Words64) (out : alloc.vec.Vec U8) (v : Slice Mldsa.Poly) (h : AllRed v.val v.val.length)
    (ho : out.val.length + 736 * v.val.length < 2 ^ 60) : key.put_polys out v ⦃ r => bytes r.val = bytes out.val ++ polyBytes v.val ⦄ := by
  unfold key.put_polys key.put_polys_loop
  refine append_loop v _ 736 out _ (fun x _ => by have : x.val.length = 256 := x.property; rw [pack_length, nats_length, this]) ho ?_ ?_
  · intro i it it' x hi e hx
    simp only [key.put_polys_loop.body, e, bind_tc_ok, lift]
    step with slice_at_spec as ⟨a, ha⟩
    have : a.val.length = 256 := a.property
    step with put_values_spec W x a.to_slice 23#usize hx (by simp [this]) (by simp)
      (fun y hy => (red_poly h hi y (by simpa [ha] using hy)).trans (by decide)) as ⟨y, hy⟩
    exact ⟨y, rfl, by simpa [ha] using hy⟩
  · intro it it' x e
    simp only [key.put_polys_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem put_fs_spec (W : Words64) (out : alloc.vec.Vec U8) (v : Slice seed_engine.fq.F) (h : RedF v.val)
    (ho : out.val.length + 32 * v.val.length < 2 ^ 60) : key.put_fs out v ⦃ r => bytes r.val = bytes out.val ++ bytesF v.val ⦄ := by
  unfold key.put_fs key.put_fs_loop
  rw [bytesF, elsF, List.flatMap_map]
  refine append_loop v _ 32 out _ (fun x hx => by
    have : x.val.length = 11 := x.property; rw [fBytes_elF (h x hx), pack_length, nats_length, this]) ho ?_ ?_
  · intro i it it' x hi e hx
    simp only [key.put_fs_loop.body, e, bind_tc_ok]
    step with slice_at_spec as ⟨a, ha⟩
    step with put_f_spec W x a hx (ha ▸ redF_get h hi) as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, ha]⟩
  · intro it it' x e
    simp only [key.put_fs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem put_ks_spec (W : Words64) (out : alloc.vec.Vec U8) (v : Slice seed_engine.k.K)
    (ho : out.val.length + 32 * v.val.length < 2 ^ 60) : key.put_ks out v ⦃ r => bytes r.val = bytes out.val ++ bytesK v.val ⦄ := by
  unfold key.put_ks key.put_ks_loop
  have := umax W
  rw [bytesK, elsK, List.flatMap_map]
  refine append_loop v _ 32 out _ (fun x _ => by rw [kBytes, le_length]) ho ?_ ?_
  · intro i it it' x hi e hx
    simp only [key.put_ks_loop.body, e, bind_tc_ok]
    step with slice_at_spec as ⟨a, ha⟩
    step with encodeK_spec a x (by omega) as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, ha]⟩
  · intro it it' x e
    simp only [key.put_ks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem wipeF (x : seed_engine.fq.F) : zeroize.Zeroize.Blanket.zeroize seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes x ⦃ _ => True ⦄ := by
  simp [zeroize.Zeroize.Blanket.zeroize, seed_engine.fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
theorem grown {a b : List U8} {x : Bytes} (h : bytes a = bytes b ++ x) : a.length = b.length + x.length := by
  simpa using congrArg List.length h
end Keys

@[step] theorem slot_spec (a b : Slice Mldsa.Poly) (s : Usize) (ha : AllRed a.val 5) (hb : AllRed b.val 6) (hs : s.val < 256) :
    key.slot a b s ⦃ r => IsF r (slotF (vq a.val 5) (vq b.val 6) s.val) ⦄ :=
  spec_mono (slot_cells a b s ha hb hs) fun _ h => isF_of _ h (slotF_eq ..).symm
@[step] theorem scaled_spec (a b : Slice Mldsa.Poly) (ha : AllRed a.val 5) (hb : AllRed b.val 6) :
    key.scaled a b ⦃ r => RedF r.val ∧ elsF r.val = (List.range 256).map (scaledF (vq a.val 5) (vq b.val 6)) ⦄ := by
  unfold key.scaled key.scaled_loop0
  have := slots_val
  have := @usize_big
  refine index_loop _ (fun k (x : alloc.vec.Vec seed_engine.fq.F) => RedF x.val ∧
    elsF x.val = (List.range k).map (scaledF (vq a.val 5) (vq b.val 6))) _ _ _ _ (by simp) ⟨by simp [RedF], by simp [elsF]⟩ ?_ ?_
  · rintro s it it' x hs e ⟨h1, h2⟩
    simp only [key.scaled_loop0.body, e, bind_tc_ok]
    step with slot_cells a b s ha hb (by omega) as ⟨u, hu⟩
    step with scale_loop u _ hu as ⟨w, hw⟩
    have hl : x.val.length = s.val := by simpa [elsF] using congrArg List.length h2
    have hw : IsF w (scaledF (vq a.val 5) (vq b.val 6) s.val) := isF_of _ hw (by
      rw [scaledF, slotF_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      have hs : s.val < 256 := by omega
      congr 2
      split
      · simp [‹i < 5›, hs, mul_comm]
      · simp [show i - 5 < 6 by omega, hs, mul_comm])
    step as ⟨y, hy⟩
    apply WP.spec_bind (wipeF w)
    intro _ _
    refine (spec_ok _).2 ⟨y, rfl, fun z hz => ?_, by rw [hy, List.range_succ, List.map_append, ← h2]; simp [elsF, hw.2]⟩
    rw [hy] at hz
    rcases List.mem_append.1 hz with hz | hz
    exacts [h1 z hz, List.eq_of_mem_singleton hz ▸ hw.1]
  · rintro it it' x e h
    simp only [key.scaled_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by simpa only [‹key.SLOTS.val = 256›] using h⟩
theorem groupWith_length {g : Group} (h : FitGroup g) {kid : Bytes} (hk : kid.length = 64) : (groupWith g kid).length = 4580 := by
  simp [groupWith, profileBytes_length, hk, rho, h.pk.1, polyBytes_length]
theorem groupBytes_length {g : Group} (h : FitGroup g) : (groupBytes g).length = 4580 := groupWith_length h (by simp)
@[step] theorem group_clone_spec (g : Group) : Group.Insts.CoreCloneClone.clone g ⦃ r => r = g ⦄ := by
  unfold Group.Insts.CoreCloneClone.clone
  obtain ⟨m, e, rfl⟩ := spec_imp_exists (Mldsa.matrix_clone_spec g.a)
  obtain ⟨t, e', ht⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 256#usize core.clone.CloneU32) g.t fun x _ => by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 x fun _ _ => rfl)
    exact e)
  simp only [profile.Profile.Insts.CoreCloneClone.clone, array_clone, vec_clone, e, e', bind_tc_ok, spec_ok, ← ht]
variable (W : Words64)
include W
@[step] theorem group_encode_spec (g : Group) (h : FitGroup g) : Group.encode g ⦃ r => bytes r.val = groupBytes g ⦄ := by
  unfold Group.encode
  have := umax W
  have := h.pk.1
  step as ⟨n, hn⟩
  step with encodeRow_spec h.row as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) a.to_slice (by simp; omega) as ⟨x1, h1⟩
  step with extend_spec x1 g.holders.to_slice (by simp [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 g.kid.to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  step as ⟨s, hs, hs'⟩
  step with extend_spec x3 s (by simp [h3, h2, h1, hs]; omega) as ⟨x4, h4⟩
  step with put_polys_spec W x4 g.t.to_slice (by simpa using h.t) (by simp [h4, h3, h2, h1, hs]; omega) as ⟨r, hr⟩
  rw [hr, h4, h3, h2, h1, hs, groupBytes, groupWith, ← ha, rho]
  simp [bytes_take]
@[step] theorem put_vectors_spec (sh : Share) (out : alloc.vec.Vec U8) (h : FitShare sh) (ho : out.val.length < 2 ^ 40) :
    Share.put_vectors sh out ⦃ r => bytes r.val = bytes out.val ++ vectors sh ⦄ := by
  unfold Share.put_vectors
  obtain ⟨-, n31, -, -, -, w400⟩ := sizes h.group.row
  have := Nat.mul_le_mul n31 w400
  have := h.s1.1; have := h.s2.1; have := h.tag.1; have := h.bitTag; have := h.tags.1; have := h.bitTags; have := h.sigmas.1
  step with put_polys_spec W out sh.s1.deref (by simpa [*] using h.s1.2) (by simp only [deref_val]; omega) as ⟨x1, h1⟩
  have l1 := Keys.grown h1
  rw [polyBytes_length, deref_val] at l1
  step with put_polys_spec W x1 sh.s2.deref (by simpa [*] using h.s2.2) (by simp only [deref_val]; omega) as ⟨x2, h2⟩
  have l2 := Keys.grown h2
  rw [polyBytes_length, deref_val] at l2
  step with put_fs_spec W x2 sh.tag.deref (by simpa using h.tag.2) (by simp only [deref_val]; omega) as ⟨x3, h3⟩
  have l3 := Keys.grown h3
  rw [deref_val, bytesF_length h.tag.2] at l3
  step with put_ks_spec W x3 sh.bit_tag.deref (by simp only [deref_val]; omega) as ⟨x4, h4⟩
  have l4 := Keys.grown h4
  rw [deref_val, bytesK_length] at l4
  step with put_fs_spec W x4 sh.tags.deref (by simpa using h.tags.2) (by simp only [deref_val]; omega) as ⟨x5, h5⟩
  have l5 := Keys.grown h5
  rw [deref_val, bytesF_length h.tags.2] at l5
  step with put_ks_spec W x5 sh.bit_tags.deref (by simp only [deref_val]; omega) as ⟨x6, h6⟩
  have l6 := Keys.grown h6
  rw [deref_val, bytesK_length] at l6
  step with put_fs_spec W x6 sh.sigmas.deref (by simpa using h.sigmas.2) (by simp only [deref_val]; omega) as ⟨x7, h7⟩
  rw [h7, h6, h5, h4, h3, h2, h1, vectors]
  simp only [deref_val, List.append_assoc]
omit W in
theorem front_length {sh : Share} (h : FitShare sh) : (front sh).length = 4678 + vectorBytes sh.group.profile := by
  simp [front, groupBytes_length h.group, vectors_length h, Store.originBytes_length]; omega
omit W in
theorem stored_length {sh : Share} (h : FitShare sh) : (storedShare sh).length = 4742 + vectorBytes sh.group.profile := by
  rw [storedShare, List.length_append, front_length h]
  simp; omega
@[step] theorem stored_bytes_spec (sh : Share) (h : FitShare sh) : Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄ := by
  unfold Share.stored_bytes
  have := umax W
  have := vectorBytes_le h.group.row
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with vector_bytes_spec W _ h.group.row as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [stored_length h]; omega
@[step] theorem body_spec (sh : Share) (h : FitShare sh) : Share.body sh ⦃ r => bytes r.val.val = front sh ⦄ := by
  unfold Share.body
  have := umax W
  have := vectorBytes_le h.group.row
  have := (sizes h.group.row).2.1
  have := h.me
  step with stored_bytes_spec W sh h as ⟨n, _⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with group_encode_spec W _ h.group as ⟨g, hg⟩
  have lg : g.val.length = 4580 := by rw [← bytes_length, hg, groupBytes_length h.group]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) g.deref (by simp) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h1
  step with alloc.vec.Vec.push_spec x1 _ (by rw [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 sh.own.to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  have l3 : x3.val.length = 4613 := by simp [h3, h2, h1, lg]
  step with put_vectors_spec W sh x3 h (by omega) as ⟨x4, h4⟩
  have l4 := Keys.grown h4
  rw [vectors_length h] at l4
  step with Store.origin_encode_spec as ⟨o, ho⟩
  step with extend_spec x4 o.to_slice (by simp; omega) as ⟨x5, h5⟩
  rw [h5, bytes_append, h4, h3, h2, h1, front, push_byte _ (by omega), ← hg, ← ho]
  simp
@[step] theorem share_encode_spec (sh : Share) (h : FitShare sh) : Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ := by
  unfold Share.encode
  have := umax W
  have := vectorBytes_le h.group.row
  step with body_spec W sh h as ⟨x, e⟩
  have l : x.val.val.length = 4678 + vectorBytes sh.group.profile := by rw [← bytes_length, e, front_length h]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with extend_spec x.val sh.setup.to_slice (by simp; omega) as ⟨r, hr⟩
  rw [hr, bytes_append, e, storedShare]; simp
omit W in
@[step] theorem own_key_spec (fresh : Array U8 32#usize) (kid : Array U8 64#usize) (me : Usize) (v : Slice U8) (h : me.val < 256) :
    key.own_key fresh kid me v ⦃ r => bytes r.val = ownKey (bytes fresh.val) (bytes kid.val) me.val (bytes v.val) ⦄ := by
  unfold key.own_key
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step with oracle_spec "nunatak-cores/own" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨s, hs⟩
  step with squeeze_array s _ hs as ⟨s', y, hy, _⟩
  rw [hy, ownKey, push_byte me h]
  simp [joined, parts, Array.make]
@[step] theorem bound_spec (sh : Share) (d : Slice U8) (h : FitShare sh) : key.bound sh d ⦃ r => bytes r.val.val = boundOf sh (bytes d.val) ⦄ := by
  unfold key.bound
  step with body_spec W sh h as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok]
  step with digest_spec "nunatak-cores/keys" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  rw [ha, boundOf, ← hz]
  simp [joined, parts, Array.make]
omit W in
theorem fit_with {sh : Share} (h : FitShare sh) (o d) : FitShare { sh with origin := o, setup := d } :=
  ⟨h.group, h.me, h.s1, h.s2, h.tag, h.bitTag, h.tags, h.bitTags, h.sigmas⟩
@[step] theorem bind_spec (sh : Share) (h : FitShare sh) (o) (d : Slice U8) : Share.bind sh o d ⦃ sh' =>
    sh' = { sh with origin := o, setup := sh'.setup } ∧ bytes sh'.setup.val = boundOf sh' (bytes d.val) ⦄ := by
  unfold Share.bind
  step with bound_spec W _ d (fit_with h o sh.setup) as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_slice, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s, hs⟩
  subst s
  rw [Array.from_slice_val _ _ (by simp), to_slice_val, hz]; rfl
omit W in
theorem matches_spec (sh : Share) (k : seed_engine.keys.Keys) :
    Share.matches sh k ⦃ r => (r = true ↔ Suits sh k ∧ k.tag.digest.val = []) ⦄ := by
  unfold Share.matches Suits
  simp only [sealed_eq, family_eq, family_empty, bind_tc_ok]
  by_cases z : sh.group.profile.sealed = k.«seal».isSome
  swap
  · simp [z]
  simp only [z, if_true, bind_tc_ok, decide_eq_true_eq, and_true]
  split
  swap
  · exact (spec_ok _).2 ⟨by simp, fun a => absurd a.2 ‹_›⟩
  rename_i plain
  simp only [plain, and_true]
  step with fits' as ⟨b, hb⟩
  rw [array_eq, ← hb]
  by_cases c : k.terms.holders = sh.group.holders <;> split_ifs <;> simp_all
@[step] theorem share_fits_spec (sh : Share) (k : seed_engine.keys.Keys) (f : FitShare sh) (h : Either k) :
    Share.fits sh k ⦃ r => (r = true ↔ HasAdmitted sh k) ⦄ := by
  unfold Share.fits HasAdmitted
  step with matches_spec as ⟨b, hb⟩
  rw [and_iff_left h.fit.tag.1] at hb
  split
  · simp only [full_slice, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with Sealed.delta_spec W h.fit.by h.marks.1 as ⟨y, hy⟩
    step with bound_spec W sh _ f as ⟨z, hz⟩
    step with same_spec as ⟨r, hr⟩
    rw [to_slice_val, hy] at hz
    rw [hr, ← hz, ← hb]; simp [‹b = true›]
  · simp [← hb, *]
theorem report_spec (sh : Share) (k : seed_engine.keys.Keys) (f : FitShare sh) (h : Either k) : Share.report sh k ⦃ r => match r with
    | some x => HasAdmitted sh k ∧ x.kid = sh.group.kid ∧ x.tr = sh.group.tr ∧ bytes x.profile.val = profileBytes sh.group.profile ∧
        x.holders = sh.group.holders ∧ x.setup = k.«name» ∧ x.keys = k.origin ∧ x.shares = sh.origin
    | none => ¬ HasAdmitted sh k ⦄ := by
  unfold Share.report
  step with share_fits_spec W sh k f h as ⟨b, hb⟩
  split
  · step with Keys.encode' W f.group.row as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (Store.report_of_spec ..) fun r ⟨r1, r2, r3, r4, r5, r6, r7⟩ => (spec_ok _).2 ?_
    have ad := hb.1 ‹_›
    exact ⟨ad, r1, r2, by rw [r3, to_slice_val, ha], r4.trans ad.1.2.1, r5, r6, r7⟩
  · exact (spec_ok _).2 (mt hb.2 ‹_›)
omit W in
theorem off_family (sh : Share) (k : seed_engine.keys.Keys) (h : k.tag.digest.val ≠ []) :
    Share.fits sh k = ok false ∧ Share.report sh k = ok none := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (matches_spec sh k)
  obtain rfl : b = false := Bool.eq_false_iff.2 fun c => h (hb.1 c).2
  have f : Share.fits sh k = ok false := by unfold Share.fits; rw [e, bind_tc_ok]; rfl
  exact ⟨f, by unfold Share.report; rw [f, bind_tc_ok]; rfl⟩

end Refine.NunatakCores.Proof
