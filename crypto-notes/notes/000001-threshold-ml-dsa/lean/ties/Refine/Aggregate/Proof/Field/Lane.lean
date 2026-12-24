import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Field.MathReduce
import Refine.Aggregate.Proof.Std
import Rust.AggregateVerify.Funs.Field

namespace Refine.Aggregate.Field
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Math.Field aggregate_verify
open Aggregate.Iop.Fields (K E2 E4 word)
open Aggregate.Circuit (xK)

@[step] theorem wrapping_neg_spec (x : U64) :
    core.num.U64.wrapping_neg x ⦃ r => r.val = negW x.val ⦄ := by
  unfold core.num.U64.wrapping_neg
  refine (spec_ok _).2 ?_
  show (-x.bv).toNat = _
  rw [BitVec.toNat_neg]; rfl

theorem cast128_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  have hx := x.hBounds
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq] at *
  exact Nat.mod_eq_of_lt (by omega)
theorem cast64_val (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.U64_numBits_eq]
theorem not15_val : (~~~15#u64 : U64).val = 0xfffffffffffffff0 := by decide
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem softW_val : (22685491128062564230891640495451214097#u128 : U128).val = softW := by rfl
theorem wrapping_mul128 (x y : U128) : (core.num.U128.wrapping_mul x y).val = x.val * y.val % 2 ^ 128 := by
  rw [core.num.U128.wrapping_mul_val_eq, ← size128]; simp
theorem castU8_val (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  have hx := x.hBounds
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
theorem low_bit {I i : U8} {j : Usize} (h : i.val = (I &&& 1#u8).val) (h' : j = UScalar.cast .Usize i) :
    j.val = I.val % 2 := by
  rw [h', castU8_val, h, UScalar.val_and]; exact Nat.and_one_is_mod _
theorem high_bit {I i : U8} {j : Usize} (h : i.val = I.val >>> 4) (h' : j = UScalar.cast .Usize i) :
    j.val = I.val / 16 := by
  rw [h', castU8_val, h, Nat.shiftRight_eq_div_pow]

def lane (v : clmul.imp.V) (i : ℕ) : ℕ := v.val[i]!.val
noncomputable def toV (v : clmul.imp.V) : K := wideK (lane v 0) (lane v 1)
def VOk (v : clmul.imp.V) : Prop := lane v 1 < 2 ^ 63

theorem lane_lt (v : clmul.imp.V) (i : ℕ) : lane v i < 2 ^ 64 := by
  exact v.val[i]!.hBounds

@[step] theorem part_spec (w : U64) (k : U32) : clmul.part w k ⦃ r => r.val = partN w.val k.val ⦄ := by
  unfold clmul.part
  step as ⟨i, hi⟩
  have h4 : i.val < 4 := by rw [hi]; exact Nat.mod_lt _ (by norm_num)
  step*
  rw [cast128_val, i2_post, UScalar.val_and, i1_post, size64, partN, ← hi, ← softM_shl h4]
  rfl

@[step] theorem quarter_spec (a b : U64) (r : U32) (h : r.val < 4) :
    clmul.quarter a b r ⦃ q => q.val = quarterN a.val b.val r.val ⦄ := by
  unfold clmul.quarter
  have hW := softW_val
  generalize (22685491128062564230891640495451214097#u128 : U128) = W at hW ⊢
  step*
  have high : (~~~15#u64 : U64).val = 0xfffffffffffffff0 := not15_val
  have low : (15#u64 : U64).val = 15 := rfl
  simp only [UScalar.val_xor, UScalar.val_and, wrapping_mul128, cast128_val, size128, softW_shl h,
    part_part_mod, low_part_mod, *]
  rfl

@[step] theorem soft_spec (a b : U64) :
    clmul.soft a b ⦃ r => r.1.val = loOf (softN a.val b.val) ∧ r.2.val = hiOf (softN a.val b.val) ⦄ := by
  unfold clmul.soft
  step*
  constructor <;> simp only [cast64_val, UScalar.val_xor, *] <;> rfl

@[step] theorem V_new_spec (lo hi : U64) :
    clmul.imp.V.new lo hi ⦃ v => lane v 0 = lo.val ∧ lane v 1 = hi.val ⦄ := by
  unfold clmul.imp.V.new
  simp [lane, Array.make_val]

@[step] theorem V_get_spec (v : clmul.imp.V) :
    clmul.imp.V.get v ⦃ a => a = v ⦄ := by
  unfold clmul.imp.V.get
  simp

@[step] theorem V_zero_spec :
    clmul.V.zero ⦃ v => lane v 0 = 0 ∧ lane v 1 = 0 ∧ toV v = 0 ∧ VOk v ⦄ := by
  unfold clmul.V.zero
  step*
  simp [toV, VOk, *]

@[step] theorem V_xor_spec (a b : clmul.imp.V) :
    clmul.imp.V.xor a b ⦃ v => lane v 0 = lane a 0 ^^^ lane b 0 ∧ lane v 1 = lane a 1 ^^^ lane b 1 ∧
      toV v = toV a + toV b ∧ (VOk a → VOk b → VOk v) ⦄ := by
  unfold clmul.imp.V.xor
  have h : ∀ v : clmul.imp.V, lane v 0 = lane a 0 ^^^ lane b 0 ∧ lane v 1 = lane a 1 ^^^ lane b 1 →
      lane v 0 = lane a 0 ^^^ lane b 0 ∧ lane v 1 = lane a 1 ^^^ lane b 1 ∧
      toV v = toV a + toV b ∧ (VOk a → VOk b → VOk v) := fun v ⟨h0, h1⟩ =>
    ⟨h0, h1, by rw [toV, h0, h1, wideK_xor]; rfl, fun x y => by
      unfold VOk at *; rw [h1]; exact Nat.xor_lt_two_pow x y⟩
  step*
  apply h
  simp [lane, Array.make_val, *]

@[step] theorem V_los_spec (a b : clmul.imp.V) :
    clmul.imp.V.los a b ⦃ v => lane v 0 = lane a 0 ∧ lane v 1 = lane b 0 ⦄ := by
  unfold clmul.imp.V.los
  step*
  simp [lane, Array.make_val, *]

@[step] theorem V_his_spec (a b : clmul.imp.V) :
    clmul.imp.V.his a b ⦃ v => lane v 0 = lane a 1 ∧ lane v 1 = lane b 1 ⦄ := by
  unfold clmul.imp.V.his
  step*
  simp [lane, Array.make_val, *]

@[step] theorem V_shl_spec (N : I32) (a : clmul.imp.V) (h0 : 0 ≤ N.val) (h : N.val < 64) :
    clmul.imp.V.shl N a ⦃ v => lane v 0 = lane a 0 <<< N.toNat % 2 ^ 64 ∧ lane v 1 = lane a 1 <<< N.toNat % 2 ^ 64 ⦄ := by
  unfold clmul.imp.V.shl
  step*
  simp [lane, Array.make_val, size64, *]

@[step] theorem V_shr_spec (N : I32) (a : clmul.imp.V) (h0 : 0 ≤ N.val) (h : N.val < 64) :
    clmul.imp.V.shr N a ⦃ v => lane v 0 = lane a 0 >>> N.toNat ∧ lane v 1 = lane a 1 >>> N.toNat ⦄ := by
  unfold clmul.imp.V.shr
  step*
  simp [lane, Array.make_val, *]

@[step] theorem V_mul_spec (HW : Bool) (I : U8) (a b : clmul.imp.V) (h : I.val < 32) :
    clmul.V.mul HW I a b ⦃ v => toV v = word (lane a (I.val % 2)) * word (lane b (I.val / 16)) ∧ VOk v ⦄ := by
  have key : ∀ v : clmul.imp.V, lane v 0 = loOf (softN (lane a (I.val % 2)) (lane b (I.val / 16))) →
      lane v 1 = hiOf (softN (lane a (I.val % 2)) (lane b (I.val / 16))) →
      toV v = word (lane a (I.val % 2)) * word (lane b (I.val / 16)) ∧ VOk v := fun v h0 h1 =>
    ⟨by rw [toV, h0, h1, wideK_soft (lane_lt _ _) (lane_lt _ _)],
      by rw [VOk, h1]; exact hiOf_soft_lt _ (lane_lt _ _)⟩
  unfold clmul.V.mul clmul.imp.V.get
  simp only [bind_tc_ok]
  step*
  · have := low_bit i_post i1_post; scalar_tac
  · have := high_bit i3_post i4_post; scalar_tac
  · have e1 : i2.val = lane a (I.val % 2) := by
      rw [lane, ← low_bit i_post i1_post, i2_post, getElem!_pos]
    have e2 : i5.val = lane b (I.val / 16) := by
      rw [lane, ← high_bit i3_post i4_post, i5_post, getElem!_pos]
    exact key v (by rw [v_post, lo_post, e1, e2]) (by rw [v_post1, lo_post1, e1, e2])

@[step] theorem V_reduce_spec (a b : clmul.imp.V) :
    clmul.V.reduce a b ⦃ v => word (lane v 0) = toV a ∧ word (lane v 1) = toV b ⦄ := by
  unfold clmul.V.reduce
  step*
  constructor
  · rw [toV, ← word_reduceN (lane_lt _ _) (lane_lt _ _)]; simp only [*, reduceN, reduceH]; rfl
  · rw [toV, ← word_reduceN (lane_lt _ _) (lane_lt _ _)]; simp only [*, reduceN, reduceH]; rfl

@[step] theorem V_reduce_one_spec (HW : Bool) (a : clmul.imp.V) :
    clmul.V.reduce_one HW a ⦃ v => word (lane v 0) = toV a ⦄ := by
  unfold clmul.V.reduce_one
  exact WP.spec_mono (V_reduce_spec a a) fun v h => h.1

@[step] theorem V_times_x_spec (a : clmul.imp.V) (h : VOk a) :
    clmul.V.times_x a ⦃ v => toV v = xK * toV a ⦄ := by
  unfold clmul.V.times_x
  step*
  rw [toV, toV, ← wideK_times_x (lane_lt _ _) ((wide_lt_iff (lane_lt _ _) _).2 h)]; simp only [*]; rfl

@[step] theorem kmul_const_spec (a b : U64) :
    field.kmul_const a b ⦃ r => toK r = toK a * toK b ⦄ := by
  unfold field.kmul_const
  step*
  rw [toK, toK, toK, ← word_kmul_const a.hBounds b.hBounds, ← lo_post, ← lo_post1]
  clear lo_post lo_post1
  simp only [UScalar.val_xor, size64, constN, constH, *]

@[step] theorem kmul_spec (a b : U64) :
    field.kmul a b ⦃ r => toK r = toK a * toK b ⦄ := by
  unfold field.kmul field.kmul_slow clmul.hw
  step*

@[step] theorem kmul_x_spec (a : U64) :
    field.kmul_x a ⦃ r => toK r = xK * toK a ⦄ := by
  unfold field.kmul_x
  step*
  rw [toK, toK, ← word_kmulXN a.hBounds]
  simp only [UScalar.val_xor, UScalar.val_and, size64, kmulXN, *]; rfl

theorem toK_xor (a b : U64) : toK (a ^^^ b) = toK a + toK b := by
  rw [toK, UScalar.val_xor, word_xor]; rfl

end Refine.Aggregate.Field

namespace Aggregate.Reader
export Refine.Aggregate.Field (kmul_const_spec kmul_spec kmul_x_spec toK_xor)
end Aggregate.Reader
