import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.Tested
/-! # The game with one party: on true forms the tests of h are those of the checks -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common
open Graupel.Keygen.Whole (Target values uploaded places layout group honest)
open Graupel.Keygen.Checks (P' digitSum groupWeight centred)
open Graupel.Keygen.Whole.Cells Graupel.Keygen.Whole.Tests
attribute [local irreducible] rowsUnderSk rowsUnderOk places group

theorem honest_univ (N : ℕ) : honest N univ = ∅ := eq_empty_of_forall_notMem fun j e => (mem_filter.1 e).2.2 (mem_univ j)
theorem tested : Tested := by
  intro T N L ω R s t v one set h
  unfold upload
  generalize L.start N univ R = z
  have form (f) : v.forms f = f.on v.table v.bits v.weights (values L ω R v) 1 := (sub_eq_zero.1 (h f)).symm
  obtain ⟨bit, k1, k2, k3, k4⟩ := set.tests
  have sums (t : Target) {ι : Type} [Fintype ι] (u : ι → ZMod t.p) (a : ι → ℤ) h :
      digitSum (P' := P') u a (fun k => values L ω R v (.bare (.digit ⟨t, k⟩))) = fun k => v.forms (.digit ⟨t, k⟩) :=
    (sums_eq v.table v.bits v.weights _ 1 t u a h).trans (funext fun k => (form _).symm)
  refine ⟨funext fun b => ?_, ⟨⟨k1, ?_, ?_⟩, fun l c => ?_, fun c => ?_, fun l c => ?_⟩, sized⟩
  · exact (add_zero _).symm.trans ((on_bit ..).symm.trans ((form _).symm.trans (bit b)))
  · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun r _ => congrArg (ZMod.valMinAbs · ^ 2) ?_)) k2
    exact (cast_image v.bits (by norm_num) ..).trans ((form _).trans (on_second ..)).symm
  · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun r _ => congrArg (ZMod.valMinAbs · ^ 2) ?_)) k3
    refine (cast_image v.bits (by norm_num) ..).trans (Eq.trans ?_ ((form _).trans (on_third ..)).symm)
    simp only [uploaded, value_secret, Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_zero, ← sub_sub, mul_sub, sum_sub_distrib,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, Fin.val_zero]
    ring
  · have e := sums (.rows l c) (groupWeight (uploaded T N univ L ω R z v) v.bits l (v.weights.1 l c))
      (Sum.elim (uploaded T N univ L ω R z v).values (centred (uploaded T N univ L ω R z v).mask)) fun g g0 => by
        rw [weight_congr (U := uploaded T N univ L ω R z v) (U' := Keygen.Whole.upload v.table) rfl, Fintype.sum_sum_type,
          Fintype.sum_sum_type, ← places.sum_comp, sum_cell, sum_bare]
        simp only [Target.weight, g0, zero_mul, sum_const_zero, add_zero, value_secret]
        rw [add_right_comm, add_assoc]
        refine congrArg₂ (· + ·) (sum_congr rfl fun p _ => ?_) (congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun k _ => ?_))
        · exact congrArg (fun p => g _ * (L.value p : Moulin.Fp)) (places.symm_apply_apply p).symm
        · exact congrArg (g _ * ·) (cast_centred (fun i => values L ω R v (.bare (.mask i))) i).symm
        · exact congrArg (g _ * ·) (cast_gamma k).symm
    intro J
    rw [show J = _ from e, total_congr (U := uploaded T N univ L ω R z v) (U' := Keygen.Whole.upload v.table) rfl]
    exact ⟨fun k => k4.1 _, k4.2 (.rows l c) _ rfl⟩
  · have e := sums (.key c) (fun i => ∑ r, v.weights.2.1 c r * (uploaded T N univ L ω R z v).A r i) (uploaded T N univ L ω R z v).secret
      fun g g0 => by
        rw [← places.sum_comp, sum_cell]
        simp only [Target.weight, g0, zero_mul, sum_const_zero, add_zero, value_secret]
        simp only [uploaded, Equiv.symm_apply_apply]
    intro J
    rw [show J = _ from e]
    exact ⟨fun k => k4.1 _, k4.2 (.key c) _ rfl⟩
  · have e := sums (.shares l c) (v.weights.2.2 l c) (fun j => (uploaded T N univ L ω R z v).secret (layout.key j)) fun g g0 => by
      rw [sum_cell, sum_ok _ fun p n => by cases p <;> first | exact (n _ rfl).elim | exact (congrArg (· * _) g0).trans (zero_mul _)]
      simp only [Target.weight, g0, zero_mul, sum_const_zero, add_zero, value_secret]
      exact sum_congr rfl fun k _ => congrArg (fun p => g _ * (L.value p : Moulin.Fp)) (places.symm_apply_apply _).symm
    intro β J
    rw [show J = _ from e]
    refine ⟨fun k => k4.1 _, Polynomial.C _, Polynomial.degree_C_le.trans_lt (Nat.cast_pos.2 one), Polynomial.eval_C, fun i hi => ?_⟩
    obtain ⟨j, hj, -⟩ := mem_image.1 hi
    exact absurd hj (honest_univ N ▸ notMem_empty j)
end Graupel.Adaptive.Keygen
