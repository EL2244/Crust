import Graupel.Proof.GClose
import Graupel.Proof.GLawGL
import Graupel.Proof.GLawGVGModel
import Graupel.Proof.GNormSign
import Graupel.Proof.GStep
import Graupel.Proof.GateSpec
open Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Gate
open Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG Mldsa.LawG.At120

theorem theoremG : TheoremG := by
  intro ι J V Λ _ _ _ _ _ _ Y U σ A hH hJ hU hσ ⟨b, Smax, zt, b0, b1, hS, hG⟩
  have hD := Step.dominated hG rho_pos rho_sq b0 b1 hS le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num) le_rfl
  have hC := Close.closed Step.stepLe
  have e : ((Close.record.gb : ℝ) = 5675 / 10000 ∧ (Close.record.η1 : ℝ) = 25 / 2 ^ 33) ∧
      (Close.record.m0 : ℝ) = 139 / 2 ^ 72 ∧ (Close.record.v0 : ℝ) = 37 / 2 ^ 86 := by
    simp only [Close.record]; norm_num
  rw [← hH, e.1.1, e.1.2, e.2.1, e.2.2] at hC
  exact theoremG' _ hU hJ hD (VS.normOK_signs hH hU σ hσ.1 hσ.2 200) hC
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ s0)) (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ sig))
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ eps))

theorem pow_le_exp {x : ℝ} (h : 1 ≤ x) {n : ℕ} (hn : n ≤ 2 ^ 60) : x ^ n ≤ Real.exp (2 ^ 60 * (x - 1)) :=
  calc x ^ n ≤ x ^ 2 ^ 60 := pow_le_pow_right₀ h hn
    _ ≤ Real.exp (x - 1) ^ 2 ^ 60 := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (x - 1)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem numbers : Numbers := fun B M hM => by
  have m : min B M ≤ 2 ^ 60 := (min_le_right ..).trans hM
  constructor
  · have a := pow_le_exp (x := s0) (by norm_num [s0]) m
    have b := pow_le_exp (x := sig) (by norm_num [sig]) hM
    have c := mul_le_mul a b (pow_nonneg (by norm_num [sig]) _) (Real.exp_pos _).le
    refine (Real.rpow_le_rpow (by have : (0 : ℝ) ≤ s0 := by norm_num [s0]
                                  have : (0 : ℝ) ≤ sig := by norm_num [sig]
                                  positivity) c (by norm_num)).trans ?_
    rw [← Real.exp_add, ← Real.exp_mul, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
    have := Real.log_two_gt_d9
    norm_num [s0, sig]; linarith
  · have a : ((min B M : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast m
    refine (mul_le_mul_of_nonneg_right a (by norm_num [eps])).trans ?_
    refine (pow_le_pow_iff_left₀ (by norm_num [eps]) (by positivity) (n := 10) (by norm_num)).1 ?_
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, show (-136.7 : ℝ) * (10 : ℕ) = -(1367 : ℕ) by norm_num,
      Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : (2 ^ 60 * eps) ^ 10 ≤ (2 ^ 1367 : ℚ)⁻¹)
    push_cast at this; exact this

theorem checked : QOK (769 ^ 4) 36052479040 2771423214 85377888 natUnits shiftCap (263 / 500) (56743 / 100000)
    (9602 / 10000) (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 32) (1 / 2 ^ 50) (1 / 2 ^ 41) consts 16 10 10 := by
  constructor <;> decide +kernel

theorem model : Model := by
  intro ι J V _ _ _ _ _ Y U σ q K Z dS W tilt c hH hJ hU hσ hc hN
  have e : bounds c = Cof consts (((signingPlan.low : ℝ) - signingPlan.floor - signingPlan.gap) / natUnits) c := by
    simp only [bounds, signingPlan, makePlan, Nat.cast_ofNat]
  have hA := arith_of signingPlan rho_pos rho_lt rfl (c7 := c) checked hc.1
    (by rw [show ((signingPlan.modulus : ℕ) : ℝ) = 769 ^ 4 by norm_num [signingPlan, makePlan, P4, P]]
        exact hc.2)
  rw [← e] at hA
  have hG := gateOfNum2 (Smax := ((263 / 500 : ℚ) : ℝ)) (by push_cast; exact hN)
    (by simp only [bounds, Cof]; norm_num [consts]) hA
  have h2 := hG.mono (gb' := 5675 / 10000) (cb' := 9602 / 10000) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl (by norm_num)
  have gated : Gated (source U σ) (W.acts _ q (source U σ)) :=
    ⟨shiftCap, (263 / 500 : ℚ), _, by norm_num [shiftCap], by norm_num [shiftCap], by norm_num [shiftCap], by push_cast at h2 ⊢; exact h2⟩
  refine ⟨gated, fun Ξ M _ _ S Sp A avg total => ?_⟩
  refine concl_of_model Y S _ Sp Abstract.rho (by have := rho_sq; unfold At120.rho at this; unfold Abstract.rho; rw [this]; norm_num) A _ avg
    ⟨fun j a l => avg.g_eq ▸ h2.g_pos j a l, fun j a l => avg.g_eq ▸ (h2.g_le j a l).trans_lt (by norm_num),
      fun j a l => avg.P0_eq ▸ h2.P0_pos j a l, fun j a => avg.P0_eq ▸ h2.P0_sum j a,
      fun j a l ξ => avg.pa_eq j a l ξ ▸ avg.F_nonneg .., fun j a l ξ => avg.pr_eq j a l ξ ▸ avg.Fr_nonneg .., total⟩
    (theoremG ι J V _ Y U σ _ hH hJ hU hσ gated)

end Graupel.Proof.Gate
