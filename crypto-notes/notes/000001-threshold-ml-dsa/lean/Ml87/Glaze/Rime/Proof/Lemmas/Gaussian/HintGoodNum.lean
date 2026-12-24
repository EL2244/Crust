import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodAvg2
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodCert2
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodTA
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodTB
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintGoodNum`, cut to what is used here, with no constant changed.
open Common.Smoothing

open scoped BigOperators ENNReal
open Real Finset Matrix

namespace Rime.Lemmas.GaussianHints.Good
open Common (Fq)
open Common.Smoothing (Rq)
open Common.Smoothing (th dualVar epsM)
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.Ring

theorem share_le {k l : ℕ} {s s' : Ix k l → ℝ} (hs' : ∀ i, 0 < s' i) (hss : ∀ i, s' i ≤ s i) {ε a : ℝ}
    (hε : 0 < ε)
    (h : (∑ A : Ring.Mat k l, epsM (Ring.barA A) (fun i => dualVar (s' i ^ 2))) / (Fintype.card (Ring.Mat k l) : ℝ) ≤ a * ε) :
    prA k l (fun A => ¬ Good (Abar A) s ε) ≤ ENNReal.ofReal a := by
  have hs : ∀ i, 0 < s i := fun i => (hs' i).trans_le (hss i)
  refine prA_bad_le hs hε (le_trans ?_ h)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ => ?_) (Nat.cast_nonneg _)
  exact epsM_mono _ (fun i => dualVar_pos (pow_pos (hs i) 2))
    fun i => dualVar_anti (pow_pos (hs' i) 2) (pow_le_pow_left₀ (hs' i).le (hss i) 2)

theorem share_of_cert {k l : ℕ} {s1 s2 t1 t2 : ℝ} (h1 : 0 < t1) (h2 : 0 < t2) (g1 : t1 ≤ s1) (g2 : t2 ≤ s2)
    {N : ℕ} {V1 V2 U1 U2 P1 P2 : ℚ} {L1 L2 : List Row} (e1 : t1 ^ 2 = V1) (e2 : t2 ^ 2 = V2)
    (b1 : blockOK N V1 U1 P1 L1 = true) (b2 : blockOK N V2 U2 P2 L2 = true) {e a b : ℕ}
    (ht : total k l N L1 L2 ≤ 1 / 2 ^ e) (hab : a + b ≤ e) :
    prA k l (fun A => ¬ Good (Abar A) (blk k l s1 s2) ((2 : ℝ) ^ (-(b : ℤ)))) ≤ 2⁻¹ ^ a := by
  have hss : ∀ i, blk k l t1 t2 i ≤ blk k l s1 s2 i := by
    intro i; rcases i with i | i
    · exact g1
    · exact g2
  have hm := share_le (blk_pos h1 h2) hss (ε := (2 : ℝ) ^ (-(b : ℤ))) (a := (1 / 2 : ℝ) ^ a) (by positivity) ?_
  · refine hm.trans_eq ?_
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hc := cert_sound k l N b1 b2
  have hav := avg_epsM_le k l h2 (s1 := t1)
  rw [e1, e2] at hav
  have ht' : (total k l N L1 L2 : ℝ) ≤ 1 / 2 ^ e := by
    have := (Rat.cast_le (K := ℝ)).2 ht; push_cast at this; exact this
  refine hav.trans (hc.trans (ht'.trans ?_))
  rw [_root_.zpow_neg, zpow_natCast, _root_.one_div_pow, ← div_eq_mul_inv, div_div, ← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hab)

theorem goodNum_holds : GoodNum := by
  refine ⟨?_, fun V2 hV2 => ?_⟩
  · have e1 : (√32 * 941 : ℝ) ^ 2 = ((28335392 : ℚ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have e2 : (941 : ℝ) ^ 2 = ((885481 : ℚ) : ℝ) := by norm_num
    exact share_of_cert (by positivity) (by norm_num) le_rfl le_rfl e1 e2 a1_ok a2_ok a_total
      (a := 290) (b := 110) (by norm_num)
  · have e1 : √(32 * 60000000 / 2 : ℝ) ^ 2 = ((960000000 : ℚ) : ℝ) := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have e2 : √(60000000 / 2 : ℝ) ^ 2 = ((30000000 : ℚ) : ℝ) := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hV : (60000000 : ℝ) ≤ V2 := by norm_num at hV2 ⊢; linarith
    exact share_of_cert (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith)) e1 e2 b1_ok b2_ok b_total
      (a := 9000) (b := 400) (by norm_num)

end Rime.Lemmas.GaussianHints.Good
