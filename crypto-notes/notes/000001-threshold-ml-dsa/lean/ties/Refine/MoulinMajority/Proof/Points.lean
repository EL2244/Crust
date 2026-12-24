import Refine.MoulinMajority.Proof.Batch.Tools
open Moulin
/-! # Further reads and writes of rows of points -/
noncomputable section
namespace Refine.Moulin.Pts
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Moulin.Proof
variable {n m : ℕ} {f g : ℕ → Fp} {T : Type}

theorem vec_to (v : alloc.vec.Vec T) (b : Usize) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v { «end» := b } ⦃ r => r.val = v.val.take b.val ⦄ := by
  step as ⟨r, e⟩
  simpa [List.slice] using e
theorem slice_to (v : Slice T) (b : Usize) (hb : b.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v { «end» := b } ⦃ r => r.val = v.val.take b.val ⦄ := by
  step as ⟨r, e⟩
  simpa [List.slice] using e
theorem vec_from (v : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := a } ⦃ r => r.val = v.val.drop a.val ⦄ := by
  step as ⟨r, e⟩
  simpa [List.slice] using e
theorem slice_from (v : Slice T) (a : Usize) (ha : a.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := a } ⦃ r => r.val = v.val.drop a.val ⦄ := by
  step as ⟨r, e⟩
  simpa [List.slice] using e
theorem vec_get [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ r => r = v.val[i.val]! ⦄ := by
  step as ⟨r, e⟩
  rw [e, getElem!_pos]
theorem vec_put (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i ⦃ r => ∀ y, (r.2 y).val = v.val.set i.val y ⦄ := by
  have : Inhabited T := ⟨v.val[i.val]⟩
  step as ⟨r, back, e, y⟩
  rw [e]; simp
theorem to_vec_q (s : Slice U32) : alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec field.Fq.Insts.CoreCloneClone s fun _ _ => rfl)
  rw [e]; exact (spec_ok _).2 rfl
theorem push_p (v : alloc.vec.Vec U64) (x : U64) (h : Fps v.val n f) (hx : Fp1 x (f n)) (hn : n < 2 ^ 32 - 1) :
    secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes v x ⦃ r => Fps (show alloc.vec.Vec U64 from r).val (n + 1) f ⦄ :=
  spec_mono (secret_push _ v x (by have := Rust.usize_big; rw [h.1]; omega)) fun r e => e ▸ h.push hx
theorem zeros_p (k : Usize) : alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO k ⦃ r => Fps r.val k.val 0 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ k rfl) fun r e => by rw [e.1]; exact Fps.zeros _
theorem eq_p (x y : U64) {a b : Fp} (hx : Fp1 x a) (hy : Fp1 y b) : field.Fp.Insts.CoreCmpPartialEqFp.eq x y ⦃ r => r = true ↔ a = b ⦄ := by
  simp only [field.Fp.Insts.CoreCmpPartialEqFp.eq, spec_ok, decide_eq_true_eq]
  exact hx.inj hy
theorem neg_p (x : U64) {a : Fp} (hx : Fp1 x a) : field.Fp.Insts.CoreOpsArithNegFp.neg x ⦃ r => Fp1 r (-a) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; exact fp_neg_spec x hx
theorem pow_p (x : U64) (e : U64) {a : Fp} (hx : Fp1 x a) : field.Fp.pow x e ⦃ r => Fp1 r (a ^ e.val) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; exact fp_pow_spec' x e hx
theorem value_p (x : U64) {a : Fp} (hx : Fp1 x a) : field.Fp.value x ⦃ r => r.val = a.val ⦄ := by
  simp only [field.Fp.value, spec_ok]; exact hx.val
theorem from_p (x : I64) {k : ℤ} (hx : x.val = k) : field.Fp.from_i64 x ⦃ r => Fp1 r (k : Fp) ⦄ := hx ▸ Circ.from_i64_spec x
theorem fp1_congr {x : U64} {a b : Fp} (h : Fp1 x a) (e : a = b) : Fp1 x b := e ▸ h
end Refine.Moulin.Pts
