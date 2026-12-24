import Refine.MoulinCore.Proof.Field.F4BaseUnder
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core
open Refine.Moulin.Small (F4 vals4 elem4)

theorem f4_ZERO : F4Ok field.F4.ZERO ∧ f4Of field.F4.ZERO = 0 :=
  f4_ZERO'
@[step] theorem f4_of_spec (x : field.Fp) (hx : FpOk x) :
    field.F4.of x ⦃ r => F4Ok r ∧ f4Of r = algebraMap Moulin.Fp F4 (fpOf x) ⦄ :=
  f4_of_spec' x hx
@[step] theorem f4_ONE_spec : field.F4.ONE ⦃ r => F4Ok r ∧ f4Of r = 1 ⦄ :=
  f4_ONE_spec'
@[step] theorem f4_add_spec (a b : field.F4) (ha : F4Ok a) (hb : F4Ok b) :
    field.F4.Insts.CoreOpsArithAddF4F4.add a b ⦃ r => F4Ok r ∧ f4Of r = f4Of a + f4Of b ⦄ :=
  f4_add_spec' a b ha hb
@[step] theorem f4_sub_spec (a b : field.F4) (ha : F4Ok a) (hb : F4Ok b) :
    field.F4.Insts.CoreOpsArithSubF4F4.sub a b ⦃ r => F4Ok r ∧ f4Of r = f4Of a - f4Of b ⦄ :=
  f4_sub_spec' a b ha hb
@[step] theorem f4_scale_spec (a : field.F4) (x : field.Fp) (ha : F4Ok a) (hx : FpOk x) :
    field.F4.scale a x ⦃ r => F4Ok r ∧ f4Of r = fpOf x • f4Of a ⦄ :=
  f4_scale_spec' a x ha hx
@[step] theorem f4_matrix_spec (a : field.F4) (ha : F4Ok a) :
    field.F4.matrix a ⦃ m => ∀ c s, FpOk (cell44 m c s) ∧ fpOf (cell44 m c s) = matrixOf (vals4 (f4Of a)) c s ⦄ :=
  f4_matrix_spec' a ha
@[step] theorem f4_under_spec (b : field.F4) (m : Array (Array U64 4#usize) 4#usize) (hb : F4Ok b)
    (hm : ∀ c s, FpOk (cell44 m c s)) :
    field.F4.under b m ⦃ r => F4Ok r ∧ ∀ c, vals4 (f4Of r) c = ∑ s, fpOf (cell44 m c s) * vals4 (f4Of b) s ⦄ :=
  f4_under_spec' b m hb hm
@[step] theorem f4_mul_spec (a b : field.F4) (ha : F4Ok a) (hb : F4Ok b) :
    field.F4.Insts.CoreOpsArithMulF4F4.mul a b ⦃ r => F4Ok r ∧ f4Of r = f4Of a * f4Of b ⦄ :=
  f4_mul_spec' a b ha hb
@[step] theorem f4_eq_spec (a b : field.F4) :
    field.F4.Insts.CoreCmpPartialEqF4.eq a b ⦃ r => (r = true ↔ a = b) ⦄ :=
  f4_eq_spec' a b
@[step] theorem f4_ne_spec (a b : field.F4) :
    field.F4.Insts.CoreCmpPartialEqF4.ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄ :=
  f4_ne_spec' a b
end Refine.Moulin
