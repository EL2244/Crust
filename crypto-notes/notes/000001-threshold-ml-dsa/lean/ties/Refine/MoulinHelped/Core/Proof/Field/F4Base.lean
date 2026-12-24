import Refine.MoulinHelped.Core.Proof.Field.Extension
import Refine.MoulinHelped.Core.Proof.Field.F4BaseDefs
import Refine.MoulinHelped.Core.Proof.Field.Fp
open Moulin
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_core
open Refine.Helped.Small (F4 vals4 elem4)

theorem f4_ext {x y : F4} (h : ∀ i, vals4 x i = vals4 y i) : x = y := vals4.injective (funext h)
theorem f4_vals (x : field.F4) (i : Fin 4) : vals4 (f4Of x) i = fpOf (cell4 x i) := vals4_f4Of x i
theorem f4_ok_idx {a : field.F4} (ha : F4Ok a) (i : ℕ) (hi : i < 4) :
    FpOk ((a.val)[i]'(by simp [a.property]; omega)) := ha ⟨i, hi⟩

theorem f4_add_spec' (a b : field.F4) (ha : F4Ok a) (hb : F4Ok b) :
    field.F4.Insts.CoreOpsArithAddF4F4.add a b ⦃ r => F4Ok r ∧ f4Of r = f4Of a + f4Of b ⦄ := by
  unfold field.F4.Insts.CoreOpsArithAddF4F4.add
  step*
  all_goals subst_vars
  all_goals first
    | exact f4_ok_idx ha _ (by decide)
    | exact f4_ok_idx hb _ (by decide)
    | skip
  refine ⟨fun i => ?_, f4_ext fun i => ?_⟩
  · fin_cases i <;> simp [cell4, *]
  · rw [map_add, Pi.add_apply, f4_vals, f4_vals, f4_vals]
    fin_cases i <;> simp [cell4, *]

theorem f4_sub_spec' (a b : field.F4) (ha : F4Ok a) (hb : F4Ok b) :
    field.F4.Insts.CoreOpsArithSubF4F4.sub a b ⦃ r => F4Ok r ∧ f4Of r = f4Of a - f4Of b ⦄ := by
  unfold field.F4.Insts.CoreOpsArithSubF4F4.sub
  step*
  all_goals subst_vars
  all_goals first
    | exact f4_ok_idx ha _ (by decide)
    | exact f4_ok_idx hb _ (by decide)
    | skip
  refine ⟨fun i => ?_, f4_ext fun i => ?_⟩
  · fin_cases i <;> simp [cell4, *]
  · rw [map_sub, Pi.sub_apply, f4_vals, f4_vals, f4_vals]
    fin_cases i <;> simp [cell4, *]

theorem f4_scale_spec' (a : field.F4) (x : field.Fp) (ha : F4Ok a) (hx : FpOk x) :
    field.F4.scale a x ⦃ r => F4Ok r ∧ f4Of r = fpOf x • f4Of a ⦄ := by
  unfold field.F4.scale
  step*
  all_goals subst_vars
  all_goals first
    | exact f4_ok_idx ha _ (by decide)
    | skip
  refine ⟨fun i => ?_, f4_ext fun i => ?_⟩
  · fin_cases i <;> simp [cell4, *]
  · rw [map_smul, Pi.smul_apply, smul_eq_mul, f4_vals, f4_vals]
    fin_cases i <;> simp [cell4, *, mul_comm]

theorem f4_alg (x : Fp) : algebraMap Fp F4 x = elem4 ![x, 0, 0, 0] := by
  rw [Extension.symm_eq]
  simp [Fin.sum_univ_four]
  rw [← Algebra.algebraMap_eq_smul_one, AdjoinRoot.algebraMap_eq]

theorem f4_of_spec' (x : field.Fp) (hx : FpOk x) :
    field.F4.of x ⦃ r => F4Ok r ∧ f4Of r = algebraMap Fp F4 (fpOf x) ⦄ := by
  have h0 : FpOk field.Fp.ZERO := by unfold FpOk field.Fp.ZERO; simp
  have z0 : fpOf field.Fp.ZERO = 0 := by unfold fpOf field.Fp.ZERO; simp
  unfold field.F4.of
  simp only [spec_ok]
  refine ⟨fun i => ?_, f4_ext fun i => ?_⟩
  · fin_cases i <;> simp [cell4, *]
  · rw [f4_vals, f4_alg, LinearEquiv.apply_symm_apply]
    fin_cases i <;> simp [cell4, *]

theorem f4_ONE_spec' : field.F4.ONE ⦃ r => F4Ok r ∧ f4Of r = 1 ⦄ := by
  have h1 : FpOk field.Fp.ONE := by unfold FpOk field.Fp.ONE; simp
  have v1 : fpOf field.Fp.ONE = 1 := by unfold fpOf field.Fp.ONE; simp
  unfold field.F4.ONE
  refine spec_mono (f4_of_spec' _ h1) ?_
  rintro r ⟨hr, e⟩
  exact ⟨hr, by rw [e, v1, map_one]⟩

theorem f4_ZERO' : F4Ok field.F4.ZERO ∧ f4Of field.F4.ZERO = 0 := by
  have h0 : FpOk field.Fp.ZERO := by unfold FpOk field.Fp.ZERO; simp
  have z0 : fpOf field.Fp.ZERO = 0 := by unfold fpOf field.Fp.ZERO; simp
  refine ⟨fun i => ?_, f4_ext fun i => ?_⟩
  · fin_cases i <;> simp [cell4, field.F4.ZERO, *]
  · rw [f4_vals, map_zero]
    fin_cases i <;> simp [cell4, field.F4.ZERO, *]
end Refine.Helped
