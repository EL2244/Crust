import Moulin.Proof.Chain.TopNum
import MoulinMajority.Model.ReductionConcrete
open Shared.Gauss
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Games Common Finset Real
set_option exponentiation.threshold 6000
theorem core_figure {C : Caps} (hb : C.blocks ≤ 2 ^ 67) (ho : C.opens ≤ 2 ^ 64) {n d h k : ℕ} (hn : n + (k + h) ≤ 2 ^ 300) (D : Inner)
    {Y : ℝ} (hY : mlwe ((toMLWE C).run D) + selfTarget ((toSelfTarget C).run D) ≤ Y) :
    coreBound C law21 (Gains.quantum n d h) k D ≤ 1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134 := by
  have m0 : 0 ≤ mlwe ((toMLWE C).run D) + selfTarget ((toSelfTarget C).run D) := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have k0 : 0 ≤ eKey := by unfold eKey; positivity
  have N : min C.blocks C.opens ≤ 2 ^ 64 := (min_le_right ..).trans ho
  have ho' : (C.opens : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ho
  have hn' : ((1 : ℕ) : ℝ) * n + (k + (1 : ℕ) * h) ≤ 2 ^ 300 := by push_cast; rw [one_mul, one_mul]; exact_mod_cast hn
  have e : (((1 : ℕ) : ℝ) * n + (k + (1 : ℕ) * h)) * C.opens * eCell ≤ 1 / 2 ^ 4996 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hn' ho' (by positivity) (by positivity)) (by unfold eCell; positivity)).trans
      (by norm_num [eCell])
  have y := root_le (mul_nonneg (pow_nonneg swapped_nonneg C.opens) (add_nonneg m0 k0)) (by unfold eCell; positivity) e
  have y' : (1 + 1 / 2 ^ 20) * (swapped ^ C.opens * (mlwe ((toMLWE C).run D) + selfTarget ((toSelfTarget C).run D) + eKey)) +
      2 ^ 21 * (1 / 2 ^ 4996) ≤ 1.00001 * (Y + 1 / 2 ^ 4900) := by
    have := mul_le_mul (swapped_le ho) (add_le_add hY eKey_le) (add_nonneg m0 k0) (by norm_num)
    have Y0 := m0.trans hY
    have t : (1 + 1 / 2 ^ 20) * (1.000001 * (1 / 2 ^ 5000)) + 2 ^ 21 * (1 / 2 ^ 4996) ≤ (1.00001 * (1 / 2 ^ 4900) : ℝ) := by norm_num
    generalize (1 / 2 ^ 5000 : ℝ) = u at *; generalize (1 / 2 ^ 4996 : ℝ) = u' at *; generalize (1 / 2 ^ 4900 : ℝ) = u'' at *
    nlinarith
  have z0 : 0 ≤ Y + 1 / 2 ^ 4900 := add_nonneg (m0.trans hY) (by positivity)
  have z := (rpow_le_rpow (sq_nonneg _) (y.trans y') (by norm_num : (0 : ℝ) ≤ 511 / 512)).trans ((mul_rpow (by norm_num) z0).trans_le
    (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (rpow_nonneg z0 _)))
  have w : ((min C.blocks C.opens : ℕ) : ℝ) * law21.eps ≤ 1 / 2 ^ 135 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast N) (by unfold law21; positivity) : _ ≤ 2 ^ 64 * law21.eps).trans (by norm_num [law21])
  have s := mul_le_mul (dithered_le hb) (add_le_add (mul_le_mul (tilted_le N ho) z (rpow_nonneg (sq_nonneg _) _) (by norm_num)) w)
    (add_nonneg (mul_nonneg (rpow_nonneg (by unfold law21; positivity) _) (rpow_nonneg (sq_nonneg _) _)) (by unfold law21; positivity))
    (by norm_num)
  have a : eMatrix ≤ 1 / 2 ^ 198 := by norm_num [eMatrix]
  refine (add_le_add a s).trans ?_
  have := rpow_nonneg z0 (511 / 512)
  generalize (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) = Z at *
  norm_num; nlinarith
theorem core_nonneg (C v n D) : 0 ≤ coreBound C law21 v n D := by
  have := dithered_nonneg
  unfold coreBound eMatrix law21; positivity
theorem figure_of (met : Met) (quantum : Quantum) : Concrete := fun C hh hb ho B n d h M Y hB hs hn hY => by
  refine (quantum C law21 4096 met.1 met.2 (by norm_num) (by norm_num) B n d h M hB hs).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul])
  have c := core_figure hb ho (n := n) (d := d) (h := h) (k := 34 * (C.opens + M) + 74) (by omega) _ (hY κ (mem_range.1 hκ))
  refine add_le_add eTable_le (mul_le_mul (moves_le hh) ?_ (rpow_nonneg ?_ _) (by norm_num))
  · rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]; exact rpow_le_rpow (core_nonneg ..) c (by norm_num)
  · exact core_nonneg ..
end MoulinMajority.Reduction
