import Refine.RimeEarned.Proof.Rows.Calls
import Refine.RimeEarned.Statement.Guards
/-! # The record of any row in memory -/
noncomputable section
namespace Refine.RimeEarned.Guards
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Basics Tables
set_option linter.unusedSectionVars false
variable [rime_earned.Ext]
def sizeWords (s : params.Size) : List ℕ := s.k.val :: s.v.val :: s.w.val.map fun w => (w.val % 2 ^ 64).toNat
theorem size_any (out : alloc.vec.Vec U8) (y : params.Size) (hs : y.w.val.length ≤ 6) (ho : out.val.length ≤ 2 ^ 10) :
    params.put_size out y ⦃ r => bytes r.val = bytes out.val ++ (sizeWords y).flatMap (le 8) ∧ r.val.length ≤ out.val.length + 64 ⦄ := by
  unfold params.put_size
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_spec _ _ (by simp; omega)) fun o ⟨o1, o2⟩ => ?_
  have ek : (UScalar.cast .U64 y.k).val = y.k.val := by simp
  replace o1 : bytes o.val = bytes out.val ++ [y.k.val, y.v.val].flatMap (le 8) := by rw [o1, ← ek]; rfl
  replace o2 : o.val.length = out.val.length + 16 := o2
  unfold params.put_size_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes o.val ++
    ((y.w.val.map fun w => (w.val % 2 ^ 64).toNat).take k).flatMap (le 8) ∧ r.val.length = o.val.length + 8 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < y.w.val.length := by simpa using hi
    unfold params.put_size_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (vec_index y.w i hi) fun u hu => spec_bind (put_spec _ _ (by simp; omega)) fun w ⟨w1, w2⟩ => ?_
    have eu : (IScalar.hcast .U64 u).val = (y.w.val.map fun w => (w.val % 2 ^ 64).toNat)[i.val]! := by
      rw [IScalar.hcast_val_eq, hu, getElem!_pos y.w.val _ hi, getElem!_pos (List.map _ _) _ (by simpa using hi), List.getElem_map,
        UScalarTy.U64_numBits_eq]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [w2, h2]; simp; omega⟩
    rw [w1, h1, take_succ_get _ _ (by simpa using hi), List.flatMap_append, ← eu, List.append_assoc]; rfl
  · rintro it it' r e ⟨h1, h2⟩
    unfold params.put_size_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp at h2; omega⟩
    rw [h1, o1, List.take_of_length_le (by simp), sizeWords]; simp
theorem sizes_any (x : params.Row) (n6 : x.sizes.val.length ≤ 6) (hw : ∀ s ∈ x.sizes.val, s.w.val.length ≤ 6) (out : alloc.vec.Vec U8)
    (ho : out.val.length ≤ 600) : params.Row.put_sizes x out ⦃ r =>
    bytes r.val = bytes out.val ++ (x.sizes.val.flatMap sizeWords).flatMap (le 8) ∧ r.val.length ≤ out.val.length + 384 ⦄ := by
  unfold params.Row.put_sizes params.Row.put_sizes_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++
    ((x.sizes.val.take k).flatMap sizeWords).flatMap (le 8) ∧ r.val.length ≤ out.val.length + 64 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hx : i.val < x.sizes.val.length := by simpa using hi
    unfold params.Row.put_sizes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨s, es⟩
    refine spec_bind (size_any r s (es ▸ hw _ (List.getElem_mem hx)) (by omega)) fun w ⟨w1, w2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [w1, h1, List.take_add_one, List.getElem?_eq_getElem hx, Option.toList_some, List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc, es]
  · rintro it it' r e ⟨h1, h2⟩
    unfold params.Row.put_sizes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], by simp at h2; omega⟩
set_option maxHeartbeats 800000 in
theorem row_read (x : params.Row) (lc : x.counts.val.length ≤ 25) (n6 : x.sizes.val.length ≤ 6) (hw : ∀ s ∈ x.sizes.val, s.w.val.length ≤ 6) :
    x.record ⦃ r => bytes r.val = (rowWords x).flatMap (le 8) ∧ r.length ≤ 2 ^ 10 ⦄ := by
  have big := @usize_big
  unfold params.Row.record
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun p : mldsa.params.Set × U64 => p.1 = x.set ∧ p.2.val = formatWord x.set) ?_ fun ⟨s, f⟩ ⟨hs, hf⟩ => ?_
  · cases x.set <;> exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain rfl : s = x.set := hs
  dsimp only [uncurry_apply_pair] at hf ⊢
  refine spec_bind (Pₘ := fun f : U64 => f.val = kindWord x.kind) ?_ fun k hk => ?_
  · have e : (IScalar.hcast .U64 (read_discriminant x.kind)).val + 1 = kindWord x.kind := by
      cases x.kind <;> simp [IScalar.hcast_val_eq, read_discriminant, params.Kind.read_discriminant, kindWord]
    have b : (IScalar.hcast .U64 (read_discriminant x.kind)).val + 1 ≤ 3 := by rw [e]; cases x.kind <;> decide
    exact spec_mono (U64.add_spec (by scalar_tac)) fun r hr => hr.trans e
  refine spec_bind (put_spec _ _ (by simp)) fun x0 ⟨e0, l0⟩ => ?_
  replace l0 : x0.val.length = 40 := l0
  refine spec_bind (put_spec _ _ (by simp [l0])) fun x1 ⟨e1, l1⟩ => ?_
  replace l1 : x1.val.length = 96 := by rw [l1, l0]; rfl
  refine spec_bind (put_spec _ _ (by simp [l1])) fun x2 ⟨e2, l2⟩ => ?_
  replace l2 : x2.val.length = 128 := by rw [l2, l1]; rfl
  refine spec_bind (put_spec _ _ (by simp [l2])) fun x3 ⟨e3, l3⟩ => ?_
  replace l3 : x3.val.length = 176 := by rw [l3, l2]; rfl
  refine spec_bind (put_spec _ _ (by simp [l3])) fun x4 ⟨e4, l4⟩ => ?_
  replace l4 : x4.val.length = 208 := by rw [l4, l3]; rfl
  refine spec_bind (put_spec _ _ (by simp [l4])) fun x5 ⟨e5, l5⟩ => ?_
  replace l5 : x5.val.length = 240 := by rw [l5, l4]; rfl
  refine spec_bind (put_spec _ _ (by simp [l5])) fun x6 ⟨e6, l6⟩ => ?_
  replace l6 : x6.val.length = 304 := by rw [l6, l5]; rfl
  refine spec_bind (put_spec _ _ (by simp [l6])) fun x7 ⟨e7, l7⟩ => ?_
  replace l7 : x7.val.length = 352 := by rw [l7, l6]; rfl
  refine spec_bind (put_spec _ _ (by simp [l7])) fun x8 ⟨e8, l8⟩ => ?_
  replace l8 : x8.val.length = 392 := by rw [l8, l7]; rfl
  refine spec_bind (put_spec _ _ (by simp [l8])) fun x9 ⟨e9, l9⟩ => ?_
  replace l9 : x9.val.length = 400 := by rw [l9, l8]; rfl
  refine spec_bind (put_spec _ _ (by simp [l9]; omega)) fun x10 ⟨e10, l10⟩ => ?_
  rw [deref_val] at l10 e10
  refine spec_mono (sizes_any x n6 hw _ (by omega)) fun r ⟨e11, l11⟩ => ⟨?_, by show r.val.length ≤ _; omega⟩
  rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, rowWords, ← hf, ← hk]
  simp only [List.flatMap_append, List.append_assoc, nats, Array.val_to_slice, Array.make]
  simp
  rfl
end Refine.RimeEarned.Guards
