import Refine.Aggregate.Proof.Field.Lane
import Refine.Aggregate.Proof.Field.MathTower
import Rust.AggregateVerify.Funs.Subfield
open aggregate_verify.subfield

namespace Refine.Aggregate.Field
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Math.Field aggregate_verify
open Aggregate.Iop.Fields (K E2 E4 word)
open Aggregate.Circuit (xK)

noncomputable def toW2 (w : Wide2) : E2 := w3 (toV w.val[0]!) (toV w.val[1]!) (toV w.val[2]!)
def W2Ok (w : Wide2) : Prop := VOk w.val[2]!

theorem toE2_limbs (z : S2) : toE2 z = Math.Field.e2 (word z.val[0]!.val) (word z.val[1]!.val) := rfl

theorem toE2_make (x y : U64) : toE2 (Array.make 2#usize [x, y]) = Fields.of2 x.val y.val := rfl

theorem toW2_make (x y z : clmul.imp.V) : toW2 (Array.make 3#usize [x, y, z]) = w3 (toV x) (toV y) (toV z) := rfl

theorem W2Ok_make (x y z : clmul.imp.V) : W2Ok (Array.make 3#usize [x, y, z]) ↔ VOk z := Iff.rfl

theorem s2_arr_at {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : ℕ) (h : i < a.val.length) :
    a.val[i] = a.val[i]! := (getElem!_pos a.val i h).symm

theorem S2_val (a : S2) : a.val = [a.val[0]!, a.val[1]!] := by
  have h : a.val.length = 2 := by simp
  match hl : a.val, h with
  | [x, y], _ => rfl

theorem toE2_inj {a b : S2} : toE2 a = toE2 b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨h0, h1⟩ := (of2_inj (lane_lt a 0) (lane_lt a 1) (lane_lt b 0) (lane_lt b 1)).1 h
  have e0 : a.val[0]! = b.val[0]! := UScalar.eq_of_val_eq h0
  have e1 : a.val[1]! = b.val[1]! := UScalar.eq_of_val_eq h1
  have : a.val = b.val := by rw [S2_val a, S2_val b, e0, e1]
  exact Aeneas.Std.Array.ext _ _ this
@[simp] theorem toE2_ZERO : toE2 S2.ZERO = 0 := by
  unfold S2.ZERO
  exact of2_zero
@[simp] theorem toE2_ONE : toE2 S2.ONE = 1 := by
  unfold S2.ONE
  exact of2_one
@[simp] theorem toE2_Fe_ZERO : toE2 S2.Insts.Aggregate_verifySubfieldFe.ZERO = 0 := by
  unfold S2.Insts.Aggregate_verifySubfieldFe.ZERO
  exact toE2_ZERO
@[simp] theorem toE2_Fe_ONE : toE2 S2.Insts.Aggregate_verifySubfieldFe.ONE = 1 := by
  unfold S2.Insts.Aggregate_verifySubfieldFe.ONE
  exact toE2_ONE

@[step] theorem S2_lanes_spec (a : S2) :
    S2.lanes a ⦃ v => lane v 0 = a.val[0]!.val ∧ lane v 1 = a.val[1]!.val ⦄ := by
  unfold S2.lanes
  step*
  simp_all

@[step] theorem Wide2_product_spec (HW : Bool) (a b : S2) :
    Wide2.product HW a b ⦃ w => W2Ok w ∧ toW2 w = toE2 a * toE2 b ⦄ := by
  unfold Wide2.product
  step*
  rw [W2Ok_make, toW2_make, toE2_limbs, toE2_limbs, ← w3_product]
  simp_all

@[step] theorem Wide2_scaled_spec (HW : Bool) (a : S2) (k : U64) :
    Wide2.scaled HW a k ⦃ w => W2Ok w ∧ toW2 w = toE2 a * algebraMap K E2 (toK k) ⦄ := by
  unfold Wide2.scaled
  step*
  rw [W2Ok_make, toW2_make, toE2_limbs, ← w3_scaled]
  simp_all [toK]

@[step] theorem Wide2_square_spec (HW : Bool) (a : S2) :
    Wide2.square HW a ⦃ w => W2Ok w ∧ toW2 w = toE2 a * toE2 a ⦄ := by
  unfold Wide2.square
  step*
  rw [W2Ok_make, toW2_make, toE2_limbs, ← w3_square]
  simp_all

@[step] theorem Wide2_add_spec (w o : Wide2) (h : W2Ok w) (ho : W2Ok o) :
    Wide2.add w o ⦃ r => W2Ok r ∧ toW2 r = toW2 w + toW2 o ⦄ := by
  unfold Wide2.add
  step*
  rw [W2Ok_make, toW2_make, toW2, toW2, ← w3_add]
  simp_all [W2Ok]

@[step] theorem Wide2_zero_spec :
    Wide2.zero ⦃ w => W2Ok w ∧ toW2 w = 0 ⦄ := by
  unfold Wide2.zero
  step*
  refine ⟨by assumption, ?_⟩
  show w3 (toV v) (toV v) (toV v) = 0
  simp_all [w3_zero]

@[step] theorem Wide2_add_mul_spec (w : Wide2) (a b : S2) (h : W2Ok w) :
    Wide2.add_mul w a b ⦃ w' => W2Ok w' ∧ toW2 w' = toW2 w + toE2 a * toE2 b ⦄ := by
  unfold Wide2.add_mul Wide2.add_mul.slow clmul.hw
  simp only [bind_tc_ok]
  split <;> exact spec_bind (Wide2_product_spec _ a b) fun o ho =>
    spec_mono (Wide2_add_spec w o h ho.1) fun r hr => ⟨hr.1, by rw [hr.2, ho.2]⟩

@[step] theorem Wide2_add_mul_k_spec (w : Wide2) (a : S2) (k : U64) (h : W2Ok w) :
    Wide2.add_mul_k w a k ⦃ w' => W2Ok w' ∧ toW2 w' = toW2 w + toE2 a * algebraMap K E2 (toK k) ⦄ := by
  unfold Wide2.add_mul_k Wide2.add_mul_k.slow clmul.hw
  simp only [bind_tc_ok]
  split <;> exact spec_bind (Wide2_scaled_spec _ a k) fun o ho =>
    spec_mono (Wide2_add_spec w o h ho.1) fun r hr => ⟨hr.1, by rw [hr.2, ho.2]⟩

@[step] theorem Wide2_reduce_spec (w : Wide2) (h : W2Ok w) :
    Wide2.reduce w ⦃ z => toE2 z = toW2 w ⦄ := by
  unfold Wide2.reduce
  step*
  · simp_all [W2Ok]
  · rw [toW2, ← w3_reduce, toE2_limbs]
    simp_all [lane]

@[step] theorem S2_add_spec (a b : S2) :
    S2.Insts.CoreOpsArithAddS2S2.add a b ⦃ z => toE2 z = toE2 a + toE2 b ⦄ := by
  unfold S2.Insts.CoreOpsArithAddS2S2.add
  step*
  rw [toE2_make, toE2, toE2, ← of2_xor]
  simp_all

@[step] theorem S2_add_assign_spec (a b : S2) :
    S2.Insts.CoreOpsArithAddAssignS2.add_assign a b ⦃ z => toE2 z = toE2 a + toE2 b ⦄ := by
  unfold S2.Insts.CoreOpsArithAddAssignS2.add_assign
  exact S2_add_spec a b

@[step] theorem S2_mul_spec (a b : S2) :
    S2.Insts.CoreOpsArithMulS2S2.mul a b ⦃ z => toE2 z = toE2 a * toE2 b ⦄ := by
  unfold S2.Insts.CoreOpsArithMulS2S2.mul MulS2S2S2.mul.slow clmul.hw
  simp only [bind_tc_ok]
  split <;> exact spec_bind (Wide2_product_spec _ a b) fun o ho =>
    spec_mono (Wide2_reduce_spec o ho.1) fun r hr => by rw [hr, ho.2]

@[step] theorem S2_sq_spec (a : S2) :
    S2.Insts.Aggregate_verifySubfieldFe.sq a ⦃ z => toE2 z = toE2 a * toE2 a ⦄ := by
  unfold S2.Insts.Aggregate_verifySubfieldFe.sq FeS2.sq.slow clmul.hw
  simp only [bind_tc_ok]
  split <;> exact spec_bind (Wide2_square_spec _ a) fun o ho =>
    spec_mono (Wide2_reduce_spec o ho.1) fun r hr => by rw [hr, ho.2]

@[step] theorem S2_mul_k_spec (a : S2) (k : U64) :
    S2.Insts.Aggregate_verifySubfieldFe.mul_k a k ⦃ z => toE2 z = toE2 a * algebraMap K E2 (toK k) ⦄ := by
  unfold S2.Insts.Aggregate_verifySubfieldFe.mul_k FeS2.mul_k.slow clmul.hw
  simp only [bind_tc_ok]
  split <;> exact spec_bind (Wide2_scaled_spec _ a k) fun o ho =>
    spec_mono (Wide2_reduce_spec o ho.1) fun r hr => by rw [hr, ho.2]

@[step] theorem S2_eq_spec (a b : S2) :
    S2.Insts.CoreCmpPartialEqS2.eq a b ⦃ r => r = true ↔ toE2 a = toE2 b ⦄ := by
  unfold S2.Insts.CoreCmpPartialEqS2.eq core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp), toE2_inj, Aeneas.Std.Array.eq_iff, S2_val a, S2_val b]
  generalize a.val[0]! = a0, a.val[1]! = a1, b.val[0]! = b0, b.val[1]! = b1
  simp only [List.cons.injEq, and_true, UScalar.eq_equiv]
  by_cases h0 : a0.val = b0.val <;> by_cases h1 : a1.val = b1.val <;> simp [List.allM, liftFun2, h0, h1, pure]

@[step] theorem S2_clone_spec (a : S2) :
    S2.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  unfold S2.Insts.CoreCloneClone.clone
  step*

end Refine.Aggregate.Field

namespace Aggregate.Reader
export Refine.Aggregate.Field (toW2 W2Ok toE2_inj toE2_ZERO toE2_ONE toE2_Fe_ZERO toE2_Fe_ONE Wide2_zero_spec Wide2_add_mul_spec Wide2_add_mul_k_spec Wide2_reduce_spec S2_add_spec S2_add_assign_spec S2_mul_spec S2_sq_spec S2_mul_k_spec S2_eq_spec S2_clone_spec)
end Aggregate.Reader
