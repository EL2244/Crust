import Pingo.Scores.Proof.Cheaters
/-! The terms of the continued coin below a depth need an honest total far in its tail. -/
noncomputable section
namespace Pingo.Game.Looped
open Classical Finset Real MeasureTheory ProbabilityTheory Common Coin Scores JointTest JointTest.Proof
open scoped ENNReal

theorem moment_pi1 (B : ℝ) {s : ℝ} (hs : 0 ≤ s) : mean (pi1 B) (fun n => .ofReal (exp ((1 + s) * (delta * n)))) ≤
    .ofReal (exp (s * ((1 + s) * B ^ 2 / 2 + 1.001 * delta))) := by
  rw [pi1, mean_mix _ Scores.Proof.measurable_scoreLaw]
  have one (θ : ℝ) : mean (scoreLaw θ) (fun n => .ofReal (exp ((1 + s) * (delta * n)))) ≤
      .ofReal (exp (s * (1.001 * delta))) * .ofReal (exp ((1 + s) * θ)) := by
    have e : ENNReal.ofReal (exp (s * (1.001 * delta))) * .ofReal (exp ((1 + s) * θ)) =
        .ofReal (exp (s * (1.001 * delta + θ))) * mean (scoreLaw θ) fun n => .ofReal (exp (delta * n)) := by
      rw [Scores.Proof.mean_score, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
      congr 2; ring
    rw [e, ← mean_mul]
    refine mean_mono _ fun n hn => ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    have := (abs_lt.1 ((Scores.Proof.rounding θ).2.1 n hn)).2
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith))
  refine (lintegral_mono one).trans_eq ?_
  have i := integrable_exp_mul_gaussianReal (μ := -B ^ 2 / 2) (v := (B ^ 2).toNNReal) (1 + s)
  have v := congrFun (mgf_id_gaussianReal (μ := -B ^ 2 / 2) (v := (B ^ 2).toNNReal)) (1 + s)
  simp only [mgf, id, Real.coe_toNNReal _ (sq_nonneg B)] at i v
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le), v,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; ring

theorem moment_total (H : Type) [Fintype H] (B : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    mean (honestTotal H B) (fun n => .ofReal (exp ((1 + s) * (delta * n)))) ≤
      .ofReal (exp (Fintype.card H * (s * ((1 + s) * B ^ 2 / 2 + 1.001 * delta)))) := by
  rw [honestTotal, mean_map]
  simp only [Int.cast_sum, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [Scores.Proof.mean_indep_prod (fun _ => pi1 B) fun _ n => .ofReal (exp ((1 + s) * (delta * n))), exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le,
    prod_const, card_univ]
  exact pow_le_pow_left' (moment_pi1 B hs) _

theorem geometric_sub (v n : ℤ) : geometric (v - n) = geometric v * exp (delta * n) := by
  simp only [geometric, Coin.Proof.rho_eq_exp, ← Real.rpow_intCast, ← exp_mul, mul_assoc, ← exp_add]
  congr 2; push_cast; ring

theorem le_upsilonInf (H : Type) [Fintype H] (B : ℝ) (v : ℤ) :
    .ofReal ((1 - eps) * geometric v) ≤ upsilonInf (honestTotal H B) v := by
  have := Coin.Proof.eps_lt_one; have := Coin.Proof.geometric_pos v
  rw [← mul_one (ENNReal.ofReal _), ← Scores.Proof.mean_exp_total H B, ← mean_mul]
  refine mean_mono _ fun n _ => le_trans (le_of_eq ?_) (Coin.Proof.within_coinInf (v - n)).1
  rw [geometric_sub, ← mul_assoc, ENNReal.ofReal_mul (q := exp _) (by nlinarith)]

theorem deep_le (H : Type) [Fintype H] [Nonempty H] {B : ℝ} (hB : 0 < B) {k : ℕ} {x v : ℤ} (hx : x ≤ v + 256 * k)
    (h : √(125 * Fintype.card H) * B + Fintype.card H * (B ^ 2 / 2 + 1.001 * delta) ≤ x * delta) :
    mean (honestTotal H B) (fun n => if (v - n) / 256 < -k then coinInf (v - n) else 0) ≤
      .ofReal ((1 + eps) * geometric v * exp (-62.5)) := by
  have e0 := Coin.Proof.eps_pos; have g0 := Coin.Proof.geometric_pos v; have d := Coin.Proof.delta_pos
  have m0 : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have mt := @moment_total H _ B
  generalize (Fintype.card H : ℝ) = m at h m0 mt
  set w := √(125 * m)
  have w2 : w ^ 2 = 125 * m := sq_sqrt (by positivity)
  set s := w / (m * B) with hs
  have s0 : 0 ≤ s := by positivity
  refine (mean_mono _ (g' := fun n => .ofReal ((1 + eps) * geometric v * exp (-(s * (x * delta)))) *
    .ofReal (exp ((1 + s) * (delta * n)))) fun n _ => ?_).trans ?_
  · split_ifs with c
    swap; · exact zero_le
    refine (Coin.Proof.within_coinInf (v - n)).2.trans ?_
    rw [geometric_sub, ← ENNReal.ofReal_mul (by positivity), mul_assoc _ (exp _), ← exp_add, ← mul_assoc]
    have : (x : ℝ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    nlinarith [mul_nonneg s0 (mul_nonneg (sub_nonneg.2 this) d.le)]
  · rw [mean_mul]
    refine (mul_le_mul_right (mt s0) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc _ (exp _), ← exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    have a : s * (w * B) = 125 := by rw [hs]; field_simp; linarith
    have b : m * (s * (s * B ^ 2)) = 125 := by rw [hs]; field_simp; linarith
    nlinarith [mul_le_mul_of_nonneg_left h s0]

/-- If all but the deep terms are covered by `W`, then `(1 + 2⁻⁹⁰) W` covers the whole. -/
theorem absorb {U W : ℝ≥0∞} {g : ℝ} (g0 : 0 < g) (lo : .ofReal ((1 - eps) * g) ≤ U)
    (hi : U ≤ W + .ofReal ((1 + eps) * g * exp (-62.5))) : U ≤ (1 + 2⁻¹ ^ 90) * W := by
  have e0 := Coin.Proof.eps_pos; have e1 := Scores.Proof.eps_mem.2
  have a : exp (-62.5 : ℝ) ≤ 0.9 * 2⁻¹ ^ 90 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * -62.5 = (125 : ℕ) * -1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le _).trans (by norm_num)
  have t0 := exp_pos (-62.5 : ℝ)
  set t := exp (-62.5 : ℝ)
  have w : ENNReal.ofReal ((1 - eps) * g - (1 + eps) * g * t) ≤ W := by
    rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right]; exact lo.trans hi
  rw [add_mul, one_mul]
  refine hi.trans (add_le_add_right (le_trans ?_ (mul_le_mul_right w _)) _)
  rw [show (2⁻¹ ^ 90 : ℝ≥0∞) = .ofReal (2⁻¹ ^ 90) by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have b : (1 + eps) * t ≤ 0.91 * 2⁻¹ ^ 90 := by nlinarith
  have c : (1 + eps) * t ≤ 2⁻¹ ^ 90 * (1 - eps - (1 + eps) * t) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left c g0.le]
end Pingo.Game.Looped
