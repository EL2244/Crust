import Graupel.Proof.NoiseRingFrame
import Graupel.Proof.NoiseTailFar
import Graupel.Proof.UpElseExact
open Common
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Real Graupel.Proof.Rows
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_eq chance_mono)
open scoped ENNReal

theorem mean_sparse {f : ℤ → ℝ} (pos : ∀ z, 0 ≤ f z) :
    mean sparseTernary (fun z => .ofReal (f z)) = .ofReal (15 / 16 * f 0 + (f 1 + f (-1)) / 32) := by
  rw [sparseTernary, mean_map, mean, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [show ((32 : ℕ) : ℝ≥0∞)⁻¹ = .ofReal (1 / 32) by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
  simp only [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 32 by norm_num)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (by norm_num) (pos _), Fin.sum_univ_succ, Fin.sum_univ_succ,
    sum_congr rfl fun (i : Fin 30) _ => by rw [if_neg (Fin.succ_ne_zero _), if_neg (Fin.succ_succ_ne_one _)]]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, if_true, Fin.succ_zero_eq_one, one_ne_zero, if_false]
  congr 1; push_cast; ring
theorem kept_half (S : RingSk) : 2 * ∑ σ : Emb with Kept σ, ‖σ S‖ ^ 2 ≤ ∑ σ : Emb, ‖σ S‖ ^ 2 := by
  let flip (σ : Emb) : Emb := (starRingEnd ℂ).comp σ
  have inj : Function.Injective flip := fun σ τ h => RingHom.ext fun y => (starRingEnd ℂ).injective (RingHom.congr_fun h y)
  have apart (σ : Emb) (h : Kept σ) : ¬ Kept (flip σ) := fun h' => by
    have one : σ RingSk.zeta5 * flip σ RingSk.zeta5 = 1 := by
      rw [RingHom.comp_apply, Complex.mul_conj', norm_root σ (by norm_num) zeta5_prim]; simp
    have prim := unitRoot_prim (m := 5) (by norm_num)
    rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] at one
    · exact prim.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num) (by linear_combination one)
    · exact prim.pow_ne_one_of_pos_of_lt (l := 3) (by norm_num) (by norm_num) (by linear_combination one)
    · exact prim.pow_ne_one_of_pos_of_lt (l := 3) (by norm_num) (by norm_num) (by linear_combination one)
    · exact prim.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by norm_num) (by linear_combination one)
  have other : ∑ σ : Emb with Kept σ, ‖σ S‖ ^ 2 ≤ ∑ σ : Emb with ¬ Kept σ, ‖σ S‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (s := (univ.filter Kept).image flip) (fun τ h => ?_)
      fun _ _ _ => sq_nonneg _)
    · rw [sum_image fun _ _ _ _ e => inj e]
      exact sum_congr rfl fun σ _ => by rw [RingHom.comp_apply, Complex.norm_conj]
    · obtain ⟨σ, k, rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_univ _, apart σ (mem_filter.1 k).2⟩
  linarith [sum_filter_add_sum_filter_not univ Kept fun σ : Emb => ‖σ S‖ ^ 2]
theorem weight_tail : Reshare.Range.chance (partsOf sparseTernary) (fun v => 4682 ≤ Rows.size v ^ 2) ≤ .ofReal (2 ^ (-133 : ℝ)) := by
  have t : 0 ≤ log (99 / 80) := log_nonneg (by norm_num)
  rw [chance_eq]
  refine (mean_mono _ (g' := fun v => .ofReal (exp (-(log (99 / 80) * 4682))) *
    ∏ a, ∏ k, .ofReal (exp (log (99 / 80) * (v a k : ℝ) ^ 2))) fun v _ => ?_).trans ?_
  · by_cases c : 4682 ≤ Rows.size v ^ 2
    swap; · simp [ind, c]
    simp only [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← size_square]
    exact (ind_le_one _).trans (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  · rw [mean_mul, mean_parts sparseTernary fun _ _ z => .ofReal (exp (log (99 / 80) * (z : ℝ) ^ 2)),
      mean_sparse (f := fun z => exp (log (99 / 80) * (z : ℝ) ^ 2)) fun _ => (exp_pos _).le]
    simp only [prod_const, card_univ, Fintype.card_fin, Int.cast_zero, Int.cast_one, Int.cast_neg, neg_sq, one_pow, mul_one,
      exp_log (show (0 : ℝ) < 99 / 80 by norm_num), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
    rw [← pow_mul, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le, exp_neg, mul_comm (log _),
      show (4682 : ℝ) = (4682 : ℕ) by norm_num, exp_nat_mul, exp_log (by norm_num),
      show (15 / 16 + (99 / 80 + 99 / 80) / 32 : ℝ) = 1299 / 1280 by norm_num]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Up.Sums.Wit.small_le 133 (by norm_num)))
    have : 80 ^ 4682 * 1299 ^ (15360 * 4) * 2 ^ 133 ≤ 99 ^ 4682 * 1280 ^ (15360 * 4) := by decide +kernel
    rw [div_pow, div_pow, inv_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast this
theorem heavy : Heavy := by
  refine le_trans (chance_mono _ fun v _ h => ?_) weight_tail
  have := (kept_half (RingSk.element v)).trans (frame_held v).2
  have big : (4681 : ℝ) < Rows.size v ^ 2 := by unfold etot at h; linarith
  rw [size_square] at big ⊢
  have : (4681 : ℤ) < ∑ a, ∑ k, v a k ^ 2 := by exact_mod_cast big
  exact_mod_cast this
end Graupel.Proof.Noise.Tail
