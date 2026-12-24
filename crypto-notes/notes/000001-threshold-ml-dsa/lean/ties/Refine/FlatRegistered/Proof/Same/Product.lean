-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat.Proof.Scalars
import Rust.FlatVerifyRegistered.Funs.E
/-! # The product of two words by products of integers -/
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result aggregate_flat_verify_registered Refine.Aggregate.Math.Field Refine.Flat

@[step] theorem part_spec (w : U64) (k : U32) : e.part w k ⦃ r => r.val = partN w.val k.val ⦄ := by
  unfold e.part
  step as ⟨i, hi⟩
  have h4 : i.val < 4 := by rw [hi]; exact Nat.mod_lt _ (by norm_num)
  step*
  rw [cast128_val, i2_post, UScalar.val_and, i1_post, size64, partN, ← hi, ← softM_shl h4]
  rfl

@[step] theorem quarter_spec (a b : U64) (r : U32) (h : r.val < 4) :
    e.quarter a b r ⦃ q => q.val = quarterN a.val b.val r.val ⦄ := by
  unfold e.quarter
  have hW := softW_val
  generalize (22685491128062564230891640495451214097#u128 : U128) = W at hW ⊢
  step*
  have high : (~~~15#u64 : U64).val = 0xfffffffffffffff0 := not15_val
  have low : (15#u64 : U64).val = 15 := rfl
  simp only [UScalar.val_xor, UScalar.val_and, wrapping_mul128, cast128_val, size128, softW_shl h,
    part_part_mod, low_part_mod, *]
  rfl

theorem clmul_val (a b : U64) : e.clmul_plain a b ⦃ r => r.val = softN a.val b.val ⦄ := by
  unfold e.clmul_plain
  step*
  simp only [UScalar.val_xor, softN, Nat.xor_assoc, *]

end Refine.FlatRegistered.Code
