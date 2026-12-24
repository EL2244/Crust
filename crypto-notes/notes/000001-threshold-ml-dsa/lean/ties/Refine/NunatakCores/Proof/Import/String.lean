import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Import.Draws
/-! # The string of a holder -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys Points
namespace Points
theorem flat_chunks {N : Usize} (l : List (Array U32 N)) (y : List U32) (hy : y.length = N.val * l.length)
    (h : ∀ i (hi : i < l.length), (l[i]'hi).val = (y.drop (N.val * i)).take N.val) : l.flatMap (nats ·.val) = nats y := by
  induction l generalizing y with
  | nil => rw [List.eq_nil_of_length_eq_zero hy]; rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih (y.drop N.val) (by rw [List.length_drop, hy, List.length_cons, Nat.mul_succ]; omega) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at this
      rw [this, List.drop_drop, Nat.mul_succ, Nat.add_comm]]
    have := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, List.drop_zero] at this
    rw [this, ← nats_append, List.take_append_drop]
/-- The arrays hold the words of y from place a on. -/
def Cut {N : Usize} (l : List (Array U32 N)) (y : List U32) (a n : ℕ) : Prop :=
  l.length = n ∧ ∀ i < n, (l[i]!).val = (y.drop (a + N.val * i)).take N.val
theorem Cut.flat {N : Usize} {l : List (Array U32 N)} {y a n} (h : Cut l y a n) (hy : a + N.val * n ≤ y.length) :
    l.flatMap (nats ·.val) = nats ((y.drop a).take (N.val * n)) := by
  refine flat_chunks l _ (by rw [List.length_take, List.length_drop, h.1]; omega) fun i hi => ?_
  have hi' : i < n := h.1 ▸ hi
  have := Nat.mul_le_mul_left N.val (show i + 1 ≤ n from hi')
  rw [Nat.mul_succ] at this
  rw [← getElem!_pos l i hi, h.2 i hi', List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
theorem Cut.red {N : Usize} {l : List (Array U32 N)} {y a n} (h : Cut l y a n) (hy : Red y) : ∀ x ∈ l, Red x.val := fun x hx u hu => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← getElem!_pos l i hi, h.2 i (h.1 ▸ hi)] at hu
  exact hy _ (List.mem_of_mem_drop (List.mem_of_mem_take hu))
theorem allRed {l : List Mldsa.Poly} {n} (hl : l.length = n) (h : ∀ x ∈ l, Red x.val) : AllRed l n :=
  ⟨hl.ge, fun i hi j _ => Residue.red_get (h _ (by rw [getElem!_pos l i (by omega)]; exact List.getElem_mem _)) j⟩

theorem polys_spec (v : Slice U32) (a n : Usize) (h : a.val + 256 * n.val ≤ v.val.length) :
    nunatak_cores.import.polys v a n ⦃ r => Cut r.val v.val a.val n.val ⦄ := by
  unfold nunatak_cores.import.polys
  have := v.property
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 256#usize core.clone.CloneU32) (Array.repeat 256#usize 0#u32) n (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 256#usize 0#u32) fun _ _ => rfl)
    exact e) as ⟨out, _, ho⟩
  unfold nunatak_cores.import.polys_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Mldsa.Poly) => r.val.length = n.val ∧
    ∀ i < k, (r.val[i]!).val = (v.val.drop (a.val + 256 * i)).take 256) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [nunatak_cores.import.polys_loop.body, e, bind_tc_ok]
    step as ⟨x, back, hx, hb⟩
    step as ⟨s, back', hs, hb'⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s1, hs1, hs1'⟩
    have lx : x.val.length = 256 := x.property
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU32 s s1 (by rw [hs1', Slice.length, hs]; omega) as ⟨s2, hs2⟩
    refine ⟨_, rfl, by simp [hb, h1], fun i hi => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i c
      rw [hb', hs2, Array.from_slice_val _ _ (by simp only [Slice.length] at hs1'; simp; omega), hs1, List.slice, c,
        show i5.val - i2.val = 256 by omega, e2, e1]
    · exact h2 i (by omega)
  · rintro it it' r e h
    simp only [nunatak_cores.import.polys_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem elements_spec (v : Slice U32) (a n : Usize) (h : a.val + 11 * n.val ≤ v.val.length) :
    nunatak_cores.import.elements v a n ⦃ r => Cut (N := 11#usize) r.val v.val a.val n.val ⦄ := by
  unfold nunatak_cores.import.elements
  have := v.property
  step with alloc.vec.from_elem_spec seed_engine.fq.F.Insts.CoreCloneClone seed_engine.fq.F.ZERO n rfl as ⟨out, _, ho⟩
  unfold nunatak_cores.import.elements_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec seed_engine.fq.F) => r.val.length = n.val ∧
    ∀ i < k, (r.val[i]!).val = (v.val.drop (a.val + 11 * i)).take 11) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [nunatak_cores.import.elements_loop.body, e, bind_tc_ok]
    step as ⟨x, back, hx, hb⟩
    step as ⟨s, back', hs, hb'⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s1, hs1, hs1'⟩
    have lx : x.val.length = 11 := x.property
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU32 s s1 (by rw [hs1', Slice.length, hs]; omega) as ⟨s2, hs2⟩
    refine ⟨_, rfl, by simp [hb, h1], fun i hi => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i c
      rw [hb', hs2, Array.from_slice_val _ _ (by simp only [Slice.length] at hs1'; simp; omega), hs1, List.slice, c,
        show i5.val - i2.val = 11 by omega, e2, e1]
    · exact h2 i (by omega)
  · rintro it it' r e h
    simp only [nunatak_cores.import.elements_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem to_vec' {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s ⦃ r => r.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec inst s fun x _ => hc x) fun _ h => by rw [h]; rfl
end Points

theorem string_spec (W : Words64) (g : Group) (j : Usize) (id : Array U8 64#usize) (tag : Slice seed_engine.fq.F)
    (bitTag bitPoints : Slice seed_engine.k.K)
    (points : Slice U32) (h : FitGroup g) (hj : j.val < g.profile.n.val) (h1 : tag.val.length = 256 ∧ RedF tag.val)
    (h2 : bitTag.val.length = allWords g.profile) (h3 : points.val.length = 2816 * (1 + 2 * g.profile.n.val) ∧ Red points.val)
    (h4 : bitPoints.val.length = g.profile.n.val * allWords g.profile) :
    nunatak_cores.import.string g j id tag bitTag points bitPoints ⦃ r => ∃ sh : Share, FitShare sh ∧ sh.group = g ∧ sh.me = j ∧ sh.tag.val = tag.val ∧
      sh.bit_tag.val = bitTag.val ∧ sh.bit_tags.val = bitPoints.val ∧ residuesOf sh = nats points.val ∧
      bytes r.val.val = sentString sh (bytes id.val) ⦄ := by
  unfold nunatak_cores.import.string
  have := umax W
  have sv := slots_val
  have := vectorBytes_le h.row
  obtain ⟨-, s1, -⟩ := sizes h.row
  obtain ⟨l3, r3⟩ := h3
  step as ⟨g', hg⟩
  subst hg
  step with polys_spec points 0#usize 5#usize (by simp; omega) as ⟨a, ha⟩
  step with polys_spec points 1280#usize 6#usize (by simp; omega) as ⟨b, hb⟩
  step with to_vec' seed_engine.fq.F.Insts.CoreCloneClone (fun _ => rfl) tag as ⟨c, hc⟩
  step with to_vec' seed_engine.k.K.Insts.CoreCloneClone (fun _ => rfl) bitTag as ⟨d, hd⟩
  step as ⟨n1, e1⟩
  rw [sv] at e1
  step with elements_spec points 2816#usize n1 (by simp; omega) as ⟨e, he⟩
  step with to_vec' seed_engine.k.K.Insts.CoreCloneClone (fun _ => rfl) bitPoints as ⟨f, hf⟩
  step as ⟨i1, e2⟩
  step as ⟨i2, e3⟩
  step as ⟨n2, e4⟩
  rw [sv] at e4
  step with elements_spec points i2 n2 (by omega) as ⟨u, hu⟩
  step as ⟨i4, e5⟩
  step as ⟨i5, e6⟩
  step with vector_bytes_spec W _ h.row as ⟨i6, e7⟩
  step as ⟨i7, e8⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with group_encode_spec W _ h as ⟨x, hx⟩
  have lx : x.val.length = 4580 := by rw [← bytes_length, hx, groupBytes_length h]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i7) x.deref (by simp) as ⟨y1, hy1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at hy1
  step with alloc.vec.Vec.push_spec y1 _ (by rw [hy1]; omega) as ⟨y2, hy2⟩
  step with extend_spec y2 id.to_slice (by simp [hy2, hy1]; omega) as ⟨y3, hy3⟩
  have fit : FitShare ⟨g', j, a, b, c, d, e, f, u, Array.repeat 32#usize 0#u8, .Run, Array.repeat 64#usize 0#u8⟩ :=
    ⟨h, hj, ⟨ha.1, allRed ha.1 (ha.red r3)⟩, ⟨hb.1, allRed hb.1 (hb.red r3)⟩, hc ▸ h1, hd ▸ h2, ⟨by rw [he.1]; dsimp only; omega, he.red r3⟩,
      hf ▸ h4, ⟨by rw [hu.1]; dsimp only; omega, hu.red r3⟩⟩
  step with put_vectors_spec W _ y3 fit (by simp [hy3, hy2, hy1]; omega) as ⟨y4, hy4⟩
  have l4 := Keys.grown hy4
  rw [vectors_length fit] at l4
  step with end_spec "nunatak-cores/string" (by constructor <;> decide) y4 (by simp [hy3, hy2, hy1] at l4; omega) as ⟨y5, hy5⟩
  refine ⟨_, fit, rfl, rfl, hc, hd, hf, ?_, ?_⟩
  · simp only [residuesOf, List.flatMap_append]
    rw [ha.flat (by simp; omega), hb.flat (by simp; omega), he.flat (by simp; omega), hu.flat (by simp; omega), ← nats_append, ← nats_append,
      ← nats_append]
    congr 1
    have q1 : i2.val = 2816 + 11 * n1.val := by omega
    have q2 : (points.val.drop i2.val).take (11 * n2.val) = points.val.drop i2.val := List.take_of_length_le (by simp; omega)
    show (points.val.drop 0).take 1280 ++ (points.val.drop 1280).take 1536 ++ ((points.val.drop 2816).take (11 * n1.val) ++
      (points.val.drop i2.val).take (11 * n2.val)) = _
    rw [q2, q1, ← List.drop_drop, List.take_append_drop, List.append_assoc, show 2816 = 1280 + 1536 by rfl, ← List.drop_drop,
      List.take_append_drop, List.drop_zero, List.take_append_drop]
  · have me : le 1 j.val = [byte (UScalar.cast .U8 j)] := by
      rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show j.val < 2 ^ UScalarTy.U8.numBits from (by omega : _ < 2 ^ 8))]
    rw [hy5, sentString, hy4, dealtString, hy3, hy2, hy1, me, ← hx]
    simp

end Refine.NunatakCores.Proof
