import Graupel.Lopsided.Proof.Step
import Graupel.Lopsided.Statement
import Graupel.Proof.Lem.RejectionAbstract
/-! # The rejection theorem at the lopsided key's tolerances -/
noncomputable section
namespace Graupel.Lopsided
open Graupel.Rejection.Abstract Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Mldsa.LawG.At120 hiding rho
open Graupel.Lem.Abstract (along gate_along proc_along renumber x_renumber w_renumber)
open Graupel.Proof (Gate.Hidden Gate.source Gate.pow_le_exp)
open scoped ENNReal

theorem concl (ι J V Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V] [Fintype Λ]
    (Y : Layout ι J) (U : Matrix ι ι ℝ) (σ : Signs ι) (A : Tests Y V Λ (Gate.Hidden ι)) (hH : Fintype.card ι = 20480)
    (hJ : Fintype.card J ≤ 7) (hU : Flat U) (hσ : NearUniform σ) {b Smax : ℝ} {zt} (b0 : 0 < b) (b1 : b ≤ 4681 / 100000)
    (hS : 183 / 20 * b ≤ Smax)
    (hG : FairWithin (Gate.source U σ) rho b Smax (84 / 5 * b) (6252 / 10000) (9602 / 10000) (3 / 2 ^ 47) (7 / 2 ^ 40)
      (23 / 2 ^ 41) (1 / 2 ^ 33) (1 / 2 ^ 50) (55 / 2 ^ 47) A zt) :
    Concl (Gate.source U σ) rho A 450 Close.record.s0 Close.record.sig Close.record.eps := by
  have hD := Step.dominated hG rho_pos rho_sq b0 b1 hS le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num) le_rfl
  have hC := Close.closed Step.stepLe
  have e : ((Close.record.gb : ℝ) = 6252 / 10000 ∧ (Close.record.η1 : ℝ) = 139 / 2 ^ 39) ∧
      (Close.record.m0 : ℝ) = 199 / 2 ^ 80 ∧ (Close.record.v0 : ℝ) = 253 / 2 ^ 89 := by
    simp only [Close.record]; norm_num
  rw [← hH, e.1.1, e.1.2, e.2.1, e.2.2] at hC
  exact theoremG' _ hU hJ hD (VS.normOK_signs hH hU σ hσ.1 hσ.2 200) hC
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ Close.record.s0))
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ Close.record.sig))
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ Close.record.eps))

theorem factors : ((Close.record.s0 : ℚ) : ℝ) = blockFactor ∧ ((Close.record.sig : ℚ) : ℝ) = attemptFactor ∧
    ((Close.record.eps : ℚ) : ℝ) = blockTerm := by
  simp only [Close.record, blockFactor, attemptFactor, blockTerm]; norm_num

theorem abstractClaim : AbstractClaim := by
  intro ι J V Λ _ _ _ _ _ _ Y U σ A hι hJ hU hσ ⟨b, Smax, zt, b0, b1, hS, hG⟩ β _ _ A₀ _ μ _ ch hch legal T M few E hE
  have hG' := gate_along (renumber ι) (x_renumber U σ) hG
  rw [show (16.8 : ℝ) = 84 / 5 by norm_num, show (0.6252 : ℝ) = 6252 / 10000 by norm_num,
    show (0.9602 : ℝ) = 9602 / 10000 by norm_num] at hG'
  have main := concl ι J V Λ Y U σ _ hι hJ hU hσ b0 (by norm_num at b1 ⊢; exact b1) (by norm_num at hS ⊢; exact hS) hG'
    β A₀ μ ch hch legal T M few E hE
  rw [show (along (renumber ι) A).simulated = along (renumber ι) A.simulated from rfl,
    proc_along _ (x_renumber U σ) (w_renumber U σ), proc_along _ (x_renumber U σ) (w_renumber U σ)] at main
  have p0 : (0 : ℝ) ≤ blockFactor := by norm_num [blockFactor]
  have p1 : (0 : ℝ) ≤ attemptFactor := by norm_num [attemptFactor]
  rw [factors.1, factors.2.1, factors.2.2, show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 449 / 450 by norm_num, Nat.cast_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at main
  exact main

theorem fullCount : FullCount := fun B M hM => by
  have m : min B M ≤ 2 ^ 60 := (min_le_right ..).trans hM
  constructor
  · have a := Gate.pow_le_exp (x := blockFactor) (by norm_num [blockFactor]) m
    have b := Gate.pow_le_exp (x := attemptFactor) (by norm_num [attemptFactor]) hM
    have c := mul_le_mul a b (pow_nonneg (by norm_num [attemptFactor]) _) (Real.exp_pos _).le
    refine (Real.rpow_le_rpow (by have : (0 : ℝ) ≤ blockFactor := by norm_num [blockFactor]
                                  have : (0 : ℝ) ≤ attemptFactor := by norm_num [attemptFactor]
                                  positivity) c (by norm_num)).trans ?_
    rw [← Real.exp_add, ← Real.exp_mul, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
    have := Real.log_two_gt_d9
    norm_num [blockFactor, attemptFactor]; linarith
  · have a : ((min B M : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast m
    refine (mul_le_mul_of_nonneg_right a (by norm_num [blockTerm])).trans ?_
    refine (pow_le_pow_iff_left₀ (by norm_num [blockTerm]) (by positivity) (n := 10) (by norm_num)).1 ?_
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, show (-136.7 : ℝ) * (10 : ℕ) = -(1367 : ℕ) by norm_num,
      Real.rpow_neg two_pos.le, Real.rpow_natCast, ← factors.2.2]
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : (2 ^ 60 * Close.record.eps) ^ 10 ≤ (2 ^ 1367 : ℚ)⁻¹)
    push_cast at this; exact this
end Graupel.Lopsided
