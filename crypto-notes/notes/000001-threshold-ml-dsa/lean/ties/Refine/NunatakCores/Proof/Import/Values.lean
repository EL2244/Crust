import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Keys.Write
import Refine.NunatakCores.Proof.Import.Draws
/-! # The values at zero of a split -/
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
namespace Values
theorem coefficients_eq {v : List Mldsa.Poly} {n : ℕ} (hl : v.length = n) (h : AllRed v n) :
    coefficients (vq v n) = nats (v.flatMap (·.val)) := by
  subst hl
  have e : (vq v v.length).toList = v.map Mldsa.rq := List.ext_getElem (by simp) fun i h1 h2 => by
    have hi : i < v.length := by simpa using h2
    rw [Vector.getElem_toList, Mldsa.vq_getElem v _ i hi, List.getElem_map, getElem!_pos v i hi]
  rw [coefficients, e, List.flatMap_map, nats, List.map_flatMap]
  refine List.flatMap_congr fun a ha => List.ext_getElem (by simp) fun j h1 h2 => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hj : j < 256 := by simpa using h1
  have r := h.2 i hi j hj
  rw [getElem!_pos v i hi] at r
  simp only [List.getElem_map, Vector.getElem_toList, Mldsa.rq, Vector.getElem_ofFn]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt r, getElem!_pos]
theorem elements_flat (l : List seed_engine.fq.F) : elementsF (l.flatMap (nats ·.val)) = elsF l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have la : (nats a.val).length = 11 := Rings.nats_length_F a
    rw [List.flatMap_cons, elementsF, List.length_append, la, Nat.add_comm, Nat.add_div_right _ (by norm_num), List.range_succ_eq_map,
      List.map_cons, List.map_map, elsF, List.map_cons, ← elsF, ← ih, elementsF]
    congr 1
    · rw [Nat.mul_zero, List.drop_zero, List.take_left' la]; rfl
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' la]
theorem flattened {N : Usize} (s : Slice (Array U32 N)) (h : (s.val.flatMap (·.val)).length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos h, spec_ok, Slice.from_val]
theorem flat_length {N : Usize} (l : List (Array U32 N)) : (l.flatMap (·.val)).length = N.val * l.length := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => N.val) fun x _ => x.property]; simp [Nat.mul_comm]
theorem extend32 (v : alloc.vec.Vec U32) (s : Slice U32) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s ⦃ r => r.val = v.val ++ s.val ⦄ := extend_spec' _ (fun _ => rfl) v s h
theorem red_append {a b : List U32} (ha : Red a) (hb : Red b) : Red (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)
theorem red_flat {N : Usize} {l : List (Array U32 N)} (h : ∀ a ∈ l, Red a.val) : Red (l.flatMap (·.val)) := fun x hx =>
  let ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx; h a ha x hx
theorem tags_loop (W : Words64) (tags : Slice seed_engine.fq.F) (out : alloc.vec.Vec U32) (hl : tags.val.length < 2 ^ 20)
    (ho : out.val.length < 2 ^ 20) :
    nunatak_cores.import.values_loop0 ⟨0#usize, tags.len⟩ tags out ⦃ r => r.val = out.val ++ tags.val.flatMap (·.val) ⦄ := by
  unfold nunatak_cores.import.values_loop0
  have := umax W
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => x.val = out.val ++ (tags.val.take k).flatMap (·.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < tags.val.length := by simpa using hi
    simp only [nunatak_cores.import.values_loop0.body, e, bind_tc_ok, lift]
    step with slice_at_spec as ⟨f, hf⟩
    have := flat_length (N := 11#usize) (tags.val.take i.val)
    step with extend32 x (Array.to_slice f) (by
      rw [hx, List.length_append]; erw [this]; simp; omega) as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, hx, take_succ_flat _ _ hi, hf, List.append_assoc, to_slice_val]⟩
  · intro it it' x e hx
    simp only [nunatak_cores.import.values_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, by simpa using hx⟩
theorem sigmas_loop (W : Words64) (tags : Slice seed_engine.fq.F) (scaled : alloc.vec.Vec seed_engine.fq.F) (out : alloc.vec.Vec U32)
    (S : ℕ → F) (ht : RedF tags.val) (hl : tags.val.length < 2 ^ 20) (hs : RedF scaled.val) (hS : elsF scaled.val = (List.range 256).map S)
    (ho : out.val.length < 2 ^ 30) (hr : Red out.val) :
    nunatak_cores.import.values_loop1 ⟨0#usize, tags.len⟩ tags scaled out ⦃ r => Red r.val ∧ r.val.length = out.val.length + 11 * tags.val.length ∧
      nats r.val = nats out.val ++ ((elsF tags.val).mapIdx fun i K => fCoeffs (K * S (i % 256))).flatten ⦄ := by
  unfold nunatak_cores.import.values_loop1
  have := umax W
  have := slots_val
  have ls : scaled.val.length = 256 := by simpa [elsF] using congrArg List.length hS
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => Red x.val ∧ x.val.length = out.val.length + 11 * k ∧
    nats x.val = nats out.val ++ ((elsF (tags.val.take k)).mapIdx fun i K => fCoeffs (K * S (i % 256))).flatten) _ _ _ _ (by simp)
    ⟨hr, by simp, by simp [elsF]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    have hi : i.val < tags.val.length := by simpa using hi
    simp only [nunatak_cores.import.values_loop1.body, e, bind_tc_ok, lift]
    step with slice_at_spec as ⟨f, hf⟩
    step as ⟨j, hj⟩
    rw [slots_val] at hj
    step as ⟨g, hg⟩
    have rf : Red f.val := hf ▸ redF_get ht hi
    have rg : Red g.val := hg ▸ hs _ (List.getElem_mem _)
    step with timesF_spec f g rf rg as ⟨u, hu⟩
    have lu : u.val.length = 11 := u.property
    step with extend32 x (Array.to_slice u) (by rw [to_slice_val]; omega) as ⟨y, hy⟩
    rw [to_slice_val] at hy
    refine ⟨y, rfl, hy ▸ red_append h1 hu.1, by rw [hy, List.length_append]; omega, ?_⟩
    have eg : elF g = S (i.val % 256) := by
      have := congrArg (·[j.val]?) hS
      simp only [elsF, List.getElem?_map, List.getElem?_eq_getElem (show j.val < scaled.val.length by omega),
        List.getElem?_range (show j.val < 256 by omega), Option.map_some, Option.some.injEq] at this
      rw [hg, this, hj]
    rw [hy, nats_append, h3, List.take_add_one, List.getElem?_eq_getElem hi, elsF, elsF, List.map_append, List.mapIdx_append,
      List.flatten_append, List.append_assoc, ← fCoeffs_elF u hu.1, hu.2, eg, hf, getElem!_pos tags.val _ hi]
    simp [Nat.min_eq_left hi.le]
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [nunatak_cores.import.values_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, h1, by simpa using h2, by simpa using h3⟩
theorem vq_take (v : List Mldsa.Poly) (n : ℕ) : vq (v.take n) n = vq v n :=
  Mldsa.vq_ext fun i hi => by rw [Mldsa.vq_getElem v n i hi]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi]
theorem allRed_take {v : List Mldsa.Poly} {n : ℕ} (h : AllRed v n) : AllRed (v.take n) n :=
  ⟨by have := h.1; simp; omega, fun i hi => by
    have := h.2 i hi; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi] using this⟩
theorem full_mut {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok (a.to_slice, a.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]
end Values
open Values

variable (W : Words64)
include W
theorem values_spec (x : mldsa.encode.SecretParts) (tags : Slice seed_engine.fq.F) (sk : Bytes) (hx : IsSecret x (skDecode ml65 sk))
    (ht : RedF tags.val) (hl : tags.val.length < 2 ^ 20) :
    nunatak_cores.import.values x tags ⦃ r => Red r.val ∧ r.val.length = 2816 + 22 * tags.val.length ∧
      nats r.val = atZero sk (tags.val.flatMap (nats ·.val)) ⦄ := by
  unfold nunatak_cores.import.values
  have := umax W
  obtain ⟨-, -, -, r1, e1, r2, e2, -⟩ := hx
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new,
    lift, bind_tc_ok, uncurry_apply_pair, full_slice, full_mut, Array.to_slice_mut]
  step as ⟨s3, h3, h3'⟩
  step as ⟨s4, h4⟩
  step as ⟨s6, h6, h6'⟩
  step as ⟨s7, h7⟩
  have h3 : s3.val = x.s1.val.take 5 := by simpa using h3
  have h6 : s6.val = x.s2.val.take 6 := by simpa using h6
  have a5 : ((Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).from_slice s4).val = x.s1.val.take 5 := by
    rw [h4, Array.from_slice_val _ _ (by simpa using h3'), h3]
  have a6 : ((Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice s7).val = x.s2.val.take 6 := by
    rw [h7, Array.from_slice_val _ _ (by simpa using h6'), h6]
  step with Mldsa.vector_ntt_spec _ 5#usize (by rw [to_slice_val, a5]; exact allRed_take r1) as ⟨u, u1, u2, u3⟩
  step with Mldsa.vector_ntt_spec _ 6#usize (by rw [to_slice_val, a6]; exact allRed_take r2) as ⟨v, v1, v2, v3⟩
  have lu : u.val.length = 5 := u3.1.trans (by simp)
  have lv : v.val.length = 6 := v3.1.trans (by simp)
  rw [to_slice_val, a5] at u2
  rw [to_slice_val, a6] at v2
  have u2 : vq u.val 5 = (keyS1 sk).map ntt := u2.trans (by rw [keyS1, ← e1]; exact congrArg _ (vq_take _ 5))
  have v2 : vq v.val 6 = (keyS2 sk).map ntt := v2.trans (by rw [keyS2, ← e2]; exact congrArg _ (vq_take _ 6))
  generalize hA : Array.from_slice _ u = A
  generalize hB : Array.from_slice _ v = B
  have eA : A.val = u.val := by rw [← hA, Array.from_slice_val _ _ lu]
  have eB : B.val = v.val := by rw [← hB, Array.from_slice_val _ _ lv]
  step with scaled_spec A.to_slice B.to_slice (by rw [to_slice_val, eA]; exact u1) (by rw [to_slice_val, eB]; exact v1) as ⟨sc, c1, c2⟩
  rw [to_slice_val, to_slice_val, eA, eB, u2, v2] at c2
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have fA := flat_length u.val
  have fB := flat_length v.val
  rw [lu] at fA
  rw [lv] at fB
  step with flattened A.to_slice (by rw [to_slice_val, eA, fA]; simp; omega) as ⟨p, hp⟩
  rw [to_slice_val, eA] at hp
  step with extend32 (alloc.vec.Vec.with_capacity U32 i2) p (by simp) as ⟨x1, b1⟩
  rw [with_capacity_val, List.nil_append, hp] at b1
  step with flattened B.to_slice (by rw [to_slice_val, eB, fB]; simp; omega) as ⟨p', hp'⟩
  rw [to_slice_val, eB] at hp'
  step with extend32 x1 p' (by rw [b1, hp', fA, fB]; simp; omega) as ⟨x2, b2⟩
  rw [b1, hp'] at b2
  have l2 : x2.val.length = 2816 := by rw [b2, List.length_append, fA, fB]; rfl
  step with tags_loop W tags x2 hl (by omega) as ⟨x3, b3⟩
  have l3 : x3.val.length = 2816 + 11 * tags.val.length := by
    rw [b3, List.length_append, l2]; exact congrArg _ (flat_length (N := 11#usize) tags.val)
  have rd : Red x3.val := by
    rw [b3, b2]
    exact red_append (red_append (red_flat fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [← getElem!_pos u.val i hi]; exact red_poly (lu ▸ u1) hi) (red_flat fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [← getElem!_pos v.val i hi]; exact red_poly (lv ▸ v1) hi)) (red_flat (N := 11#usize) ht)
  step with sigmas_loop W tags sc x3 _ ht hl c1 c2 (by omega) rd as ⟨r, d1, d2, d3⟩
  apply WP.spec_bind (Points.wipe _ Points.f_returns sc)
  intro _ _
  refine (spec_ok _).2 ⟨d1, by omega, ?_⟩
  rw [d3, b3, b2, atZero, elements_flat, ← u2, ← v2, coefficients_eq lu u1, coefficients_eq lv v1, nats_append, nats_append]
  simp [nats, List.map_flatMap]

end Refine.NunatakCores.Proof
