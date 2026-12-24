import Refine.MoulinHelped.Core.Proof.Field.F4BaseDefs
import Refine.MoulinHelped.Core.Proof.Field.Fq
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core

def wcell8 (x : Array U32 8#usize) (i : Fin 8) : U32 := x.val.get ⟨i.val, by simp [x.property]⟩

theorem wide_f8_ext {x y : Small.F8} (h : ∀ i, Small.vals8 x i = Small.vals8 y i) : x = y :=
  Small.vals8.injective (funext h)
theorem wide_f8_vals (x : field.F8) (i : Fin 8) : Small.vals8 (f8Of x) i = fqOf (wcell8 x i) := vals8_f8Of x i
theorem wide_f8_ok_idx {a : field.F8} (ha : F8Ok a) (i : ℕ) (hi : i < 8) :
    FqOk ((a.val)[i]'(by simp [a.property]; omega)) := ha ⟨i, hi⟩

theorem wide_f8_add (a b : field.F8) (ha : F8Ok a) (hb : F8Ok b) :
    field.F8.Insts.CoreOpsArithAddF8F8.add a b ⦃ r => F8Ok r ∧ f8Of r = f8Of a + f8Of b ⦄ := by
  unfold field.F8.Insts.CoreOpsArithAddF8F8.add
  step*
  all_goals subst_vars
  all_goals first
    | exact wide_f8_ok_idx ha _ (by decide)
    | exact wide_f8_ok_idx hb _ (by decide)
    | skip
  refine ⟨fun i => ?_, wide_f8_ext fun i => ?_⟩
  · fin_cases i <;> simp [*]
  · rw [map_add, Pi.add_apply, wide_f8_vals, wide_f8_vals, wide_f8_vals]
    fin_cases i <;> simp [wcell8, *]

theorem wide_f8_sub (a b : field.F8) (ha : F8Ok a) (hb : F8Ok b) :
    field.F8.Insts.CoreOpsArithSubF8F8.sub a b ⦃ r => F8Ok r ∧ f8Of r = f8Of a - f8Of b ⦄ := by
  unfold field.F8.Insts.CoreOpsArithSubF8F8.sub
  step*
  all_goals subst_vars
  all_goals first
    | exact wide_f8_ok_idx ha _ (by decide)
    | exact wide_f8_ok_idx hb _ (by decide)
    | skip
  refine ⟨fun i => ?_, wide_f8_ext fun i => ?_⟩
  · fin_cases i <;> simp [*]
  · rw [map_sub, Pi.sub_apply, wide_f8_vals, wide_f8_vals, wide_f8_vals]
    fin_cases i <;> simp [wcell8, *]

theorem wide_f8_ZERO : F8Ok field.F8.ZERO ∧ f8Of field.F8.ZERO = 0 := by
  have h0 : FqOk field.Fq.ZERO := by unfold FqOk field.Fq.ZERO; simp
  have z0 : fqOf field.Fq.ZERO = 0 := by unfold fqOf field.Fq.ZERO; simp
  refine ⟨fun i => ?_, wide_f8_ext fun i => ?_⟩
  · fin_cases i <;> simp [field.F8.ZERO, *]
  · rw [wide_f8_vals, map_zero]
    fin_cases i <;> simp [wcell8, field.F8.ZERO, *]
end Refine.Helped
