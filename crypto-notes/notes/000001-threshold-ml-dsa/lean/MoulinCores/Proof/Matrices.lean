import MoulinCores.Statement.Claims
import Rime.Proof.Figures.Smooth

/-! # Most matrices are good -/
noncomputable section
namespace MoulinCores
open Common Finset Classical Real
open scoped ENNReal

open Rime.Constants Rime.Lemmas in
theorem even_of_dual {A : Mat}
    (h : GaussianHints.Good (Ring.Abar (k := 6) (l := 5) A) (Ring.blk 6 5 (√32 * 1183) 1183) (2 ^ (-((111 : ℕ) : ℤ)))) :
    Smoothing.Even (1 / 2 ^ 111) (√32 * 1183) 1183 A := by
  intro w u a1 a2 t
  have lo : ∀ i, 0 < Ring.blk 6 5 (√32 * 1183) 1183 i := by rintro (i | i) <;> simp only [Ring.blk_inl, Ring.blk_inr] <;> positivity
  have le : ∀ i, Ring.blk 6 5 (√32 * 1183) 1183 i ≤ ix w i := by rintro (i | i); exacts [a1 _, a2 _]
  have b := Hints.cosetSum_diag (Ring.Abar_surjective (k := 6) (l := 5) A) (fun i => (lo i).trans_le (le i))
    (zpow_pos two_pos _).le ((CommitReveal.Ent.eps_anti _ lo le).trans h) (ix u) (vq t)
  have c : ∀ [Fintype (Ring.Vq 6)], ((Fintype.card (Ring.Vq 6) : ℕ) : ℝ) = (q : ℝ) ^ 1536 := by
    intro _
    have n : Nat.card (Fin 6 × Fin 256) = 1536 := by simp
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, n, Nat.cast_pow]
  have e : Smoothing.cosetMass A w u t = Hints.cosetSum (abar A) (ix w) (ix u) (vq t) := by
    rw [Smoothing.cosetMass, Hints.cosetSum, ← ix.tsum_eq]
    refine tsum_congr fun x => ?_
    by_cases c : image A x = t
    · rw [if_pos c, if_pos ((image_eq_iff A x t).1 c), Hints.phi, Fintype.prod_sum_type, ← finProdFinEquiv.prod_comp,
        ← finProdFinEquiv.prod_comp]
      rfl
    · rw [if_neg c, if_neg (mt (image_eq_iff A x t).2 c)]
  rw [c] at b
  rw [e, show (1 / 2 ^ 111 : ℝ) = 2 ^ (-((111 : ℕ) : ℤ)) by norm_num]
  exact b

open Rime.Lemmas Rime.Lemmas.GaussianHints Rime.Lemmas.GaussianHints.Good in
theorem goodMatrices : GoodMatrices := by
  have h := share_of_cert (k := 6) (l := 5) (s1 := √32 * 1183) (s2 := 1183) (by positivity) (by norm_num) le_rfl le_rfl
    (by rw [sq_sqrt_mul _ _ (by norm_num)]; norm_num : (√32 * 1183 : ℝ) ^ 2 = ((44783648 : ℚ) : ℝ))
    (by norm_num : (1183 : ℝ) ^ 2 = ((1399489 : ℚ) : ℝ)) d1_ok d2_ok d_total (a := 217) (b := 111) (by norm_num)
  rw [GoodMatrices, Smoothing.Mostly, one_div (2 ^ 217 : ℝ≥0∞), ENNReal.inv_pow]
  refine le_trans ?_ h
  refine ENNReal.tsum_le_tsum fun A => mul_le_mul_right ?_ _
  by_cases g : GaussianHints.Good (Ring.Abar (k := 6) (l := 5) A) (Ring.blk 6 5 (√32 * 1183) 1183) (2 ^ (-((111 : ℕ) : ℤ)))
  · exact (ind_neg (not_not.2 (even_of_dual g))).trans_le zero_le
  · exact (ind_le_one _).trans_eq (if_pos g).symm

end MoulinCores
