import Pingo.Scores.Proof.Attempt
import Glaze.Witness.KeyCheck

/-! # Controls on the rounding, the bound on `‖κ c‖` and the coin -/
noncomputable section
namespace Pingo.Scores.Witness
open MeasureTheory ProbabilityTheory Real Finset Glaze JointTest JointTest.Proof
open Pingo.Coin Pingo.Coin.Proof Pingo.Scores.Proof
open Common hiding Vec
open scoped ENNReal RealInnerProductSpace

/-- Control: with rounding to nearest in place of the coin, the mean of `e^{δ n}` at `θ̂ = δ/4` is one, which is below `e^θ̂`. -/
theorem nearest_breaks_mean :
    ∫⁻ x, .ofReal (exp (delta * round (delta / 4 / delta + nu x.1))) ∂coins = 1 ∧ 1 < exp (delta / 4) := by
  have d := Scores.Proof.delta_pos
  refine ⟨?_, one_lt_exp_iff.2 (by positivity)⟩
  rw [← measure_univ (μ := coins), ← lintegral_one]
  refine lintegral_congr_ae (ae_coins.mono fun x hx => ?_)
  have a := abs_le.1 hx.1; have b := abs_le.1 hx.2; have c := offset_mem
  have e : round (delta / 4 / delta + nu x.1) = 0 := by
    rw [round_eq_zero_iff, div_right_comm, div_self d.ne', nu]
    norm_num at a b c ⊢
    constructor <;> linarith
  simp only [e, Int.cast_zero, mul_zero, exp_zero, ENNReal.ofReal_one]

/-- Control: without the constant `c_ν` the mean of `e^{δ ν}` passes one. -/
theorem constant_needed : 1 < ∫ x, exp (delta * (x.1.1 + x.1.2)) ∂coins := by
  have e : ∀ x : (ℝ × ℝ) × ℝ, exp (delta * (x.1.1 + x.1.2)) = exp (delta * offset) * exp (delta * nu x.1) := fun x => by
    rw [← exp_add, nu]; congr 1; ring
  simp only [e]
  rw [integral_const_mul, dither.1, mul_one]
  exact one_lt_exp_iff.2 (mul_pos Scores.Proof.delta_pos (lt_trans (by norm_num) offset_mem.1))

/-- With `‖κ c‖ > B ≥ 0` the mean of `e^{δ n}` over an uncut latent is `e^{(‖κ c‖² - B²)/2}`. -/
theorem mean_of_long {d m : ℕ} (P : Party d m) (h0 : 0 ≤ P.len) (h : P.len < ‖P.kc‖) :
    mean (mix (stdGaussian (Vec (m + 1))) fun g => scoreLaw (P.padded g)) (fun n => .ofReal (exp (delta * n))) =
      .ofReal (exp ((‖P.kc‖ ^ 2 - P.len ^ 2) / 2)) := by
  have k : ‖P.key‖ ^ 2 = ‖P.kc‖ ^ 2 := by
    have p : P.pad = 0 := sqrt_eq_zero_of_nonpos (by nlinarith)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec, inner_vec]
    simp only [Party.key, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, p, mul_zero, add_zero]
  have s := shift_std P.key (F := fun _ => .ofReal (exp ((‖P.kc‖ ^ 2 - P.len ^ 2) / 2))) measurable_const
  rw [lintegral_const, measure_univ, mul_one] at s
  rw [mean_mix _ fun n => (measurable_scoreLaw n).comp (Scores.Proof.measurable_padded P), ← s]
  refine lintegral_congr fun g => ?_
  rw [mean_score, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, k, Party.padded, real_inner_comm]
  congr 2; ring

open Glaze.Witness in
/-- Control: a rest that passes the key check meets a challenge of 49 ones that is not admissible. There `‖κ c‖ > B`, the mean
of `e^{δ n}` passes one, and the score does not have the distribution `π₁`. -/
theorem length_needed : JointTest.Passes peakRest 49 44.76 ∧ let P := peakRest.party (real ones)
    let p := mix (stdGaussian (Vec (256 + 1))) fun g => scoreLaw (P.padded g)
    1 < mean p (fun n => .ofReal (exp (delta * n))) ∧ p ≠ pi1 P.len := by
  obtain ⟨r, a, -, l⟩ := admissible_needed
  refine ⟨⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩, ?_⟩
  intro P p
  have h : 1 < mean p fun n => .ofReal (exp (delta * n)) := by
    rw [mean_of_long P r.2.2.2 l, ENNReal.one_lt_ofReal, one_lt_exp_iff]
    exact half_pos (sub_pos.2 (pow_lt_pow_left₀ l r.2.2.2 two_ne_zero))
  exact ⟨h, fun e => h.ne' (e ▸ mean_pi1 _)⟩

/-- Control: no probability distribution can stand for `E_∞` in `Weights`, the true coin included. For honest signers and each
tuple of nonces, the lower bound fails at some `v`, since the geometric masses grow as `v` falls. -/
theorem continued_coin_needed {d m : ℕ} {H W : Type} [Fintype H] {I : Images d W} {η B : ℝ} {P : H → Party d m}
    {c : (H → W) → H → Vec m} (h0 : 0 ≤ η) (h : AllHonest I η B P c) (E : PMF ℤ) (y : H → Fin d → ℤ) :
    ∃ v, ∑' n, attempt I P c (fun _ => stdGaussian _) (y, n) * E (v - ∑ i, n i) <
      .ofReal ((1 - eps) / (1 + η) ^ Fintype.card H *
        (geometric v * ∏ i, tilted I (atChallenge (P i) (c (imagesOf I y) i)) (y i))) := by
  set t := ∏ i, tilted I (atChallenge (P i) (c (imagesOf I y) i)) (y i)
  have t0 : 0 < t := prod_pos fun i _ => div_pos (normal_pos (h _ i).2.1.1 _) (size_pos (h (imagesOf I y) i).2.2.2
    (h (imagesOf I y) i).2.2.2.2.1)
  have a0 : 0 < (1 - eps) / (1 + η) ^ Fintype.card H * ((1 - rho) * t) :=
    mul_pos (div_pos (sub_pos.2 eps_lt_one) (by positivity)) (mul_pos (sub_pos.2 rho_lt_one) t0)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one a0 rho_lt_one
  refine ⟨-k, lt_of_le_of_lt (b := 1) ?_ (ENNReal.one_lt_ofReal.2 ?_)⟩
  · refine (ENNReal.tsum_le_tsum fun n => mul_le_of_le_one_right' (E.coe_le_one _)).trans ?_
    rw [← map_fst_apply]; exact PMF.coe_le_one _ _
  · rw [geometric, zpow_neg, zpow_natCast, mul_right_comm (1 - rho), ← mul_assoc, ← div_eq_mul_inv]
    exact (one_lt_div (pow_pos rho_pos k)).2 hk

end Pingo.Scores.Witness
