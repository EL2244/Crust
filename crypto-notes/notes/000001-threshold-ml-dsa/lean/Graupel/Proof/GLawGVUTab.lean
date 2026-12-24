import Graupel.Proof.GLawGVUTabChk
import Graupel.Proof.GLawGVUTabChkE
import Graupel.Proof.GLawGVUTabLaw

open Finset
namespace Mldsa.LawG.VU
open Mldsa.LawG.Tab (bq bconv nrmz)

def ubq (j : ℕ) : ℚ := bq ub j

theorem d_sq_le (j : ℕ) (h : 2 ≤ j) (h' : j ≤ 1000) : (LU.d rho (2 * j)) ^ 2 ≤ (ubq j : ℝ) :=
  d_sq_of_ok (by norm_num) h h' (hermChk_sound (by norm_num) (by norm_num) (by norm_num) herm_ok j h')

theorem d_two : LU.d rho 2 = 0 := by
  have hE : LU.E (LawG.h' (2 * 1)) = LU.E (He' (2 * 1)) / √((2 * 1).factorial : ℝ) := by
    unfold Law.E LawG.h'; rw [Finset.sum_div]; simp only [mul_div_assoc]
  have hz : bconv mS gE 1 = bconv mS gO 1 := by decide +kernel
  unfold Law.d Law.c
  rw [if_neg (by norm_num), show (2 : ℕ) = 2 * 1 from rfl, hE, E_He, hz]; simp

lemma t4_abs (ω : Om) : |t4 ω| ≤ 678 := by
  have a1 := abs_le.1 (tA_abs ω.1.1); have a2 := abs_le.1 (tA_abs ω.2.1)
  have b1 := abs_le.1 (tB_abs ω.1.2); have b2 := abs_le.1 (tB_abs ω.2.2)
  simp only [t4, tC, Tab.plus]
  rw [abs_le]; constructor <;> omega

theorem exp_half_sq_le : LU.E (fun τ => Real.exp (τ ^ 2 / 2)) ≤ 179 / 40 := by
  have h := exp_of_ok ev4 (n := 4) (ub := u4)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num) t4_abs
    fun j hj => expChk_sound (by norm_num) (by norm_num) (by norm_num) exp_ok j hj
  have hq : (∑ j ∈ range 101, bq u4 j : ℚ) + 1 / 2 ^ 90 ≤ 179 / 40 := by decide +kernel
  have hq' : ((∑ j ∈ range 101, bq u4 j : ℚ) : ℝ) + 1 / 2 ^ 90 ≤ 179 / 40 := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    rw [Rat.cast_add] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> norm_num
  rw [LU_E]
  exact h.trans hq'

theorem rho_sq : rho ^ 2 = 96 / 97 := Real.sq_sqrt (by norm_num)

end Mldsa.LawG.VU
