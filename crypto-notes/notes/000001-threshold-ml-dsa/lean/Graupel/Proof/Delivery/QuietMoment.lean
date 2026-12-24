import Graupel.Proof.Delivery.NarrowNoise
import Graupel.Proof.RoundTable
import Graupel.Proof.TextLaw
open Graupel.Proof Graupel.Proof.Games
/-! # Graupel: the exponential moment of one rounded value of noise

A value of noise is at most a factor near 1 above a discrete Gaussian on the fine grid. Such a draw splits into a uniform
remainder of the rounding and a discrete Gaussian around the moved centre. The remainder lies in an interval of length 1
that is symmetric up to half a grid step, so it adds at most 1/4 to the variance. -/
noncomputable section
namespace Graupel.Luck.Quiet
open Classical Finset Real Common
open Common (mean mean_map mean_mono mean_mul mean_const mean_add)
open Common.Gauss (rho theta rho_pos theta_pos gauss_apply summable_rho)
open Graupel.Proof.Games.Engine (Near)
open Graupel.Proof.Games.Wit (κ theta_ratio)
open Graupel.Proof.Round (lg most factor)
open Graupel.NoiseDraw (bits)
open scoped ENNReal

/-- The moment of the discrete Gaussian around its centre. -/
theorem centre_mgf {s : ℝ} (hs : 2 ≤ s) (c l : ℝ) :
    mean (gauss s c) (fun y => .ofReal (exp (l * (y - c)))) ≤ .ofReal (κ * exp (l ^ 2 * s ^ 2 / 2)) := by
  have s0 : 0 < s := by linarith
  have ht := theta_pos s0 c
  have e (y : ℤ) : gauss s c y * ENNReal.ofReal (exp (l * (y - c))) =
      .ofReal (exp (l ^ 2 * s ^ 2 / 2) / theta s c * rho s (y - (c + l * s ^ 2))) := by
    rw [gauss_apply s0.ne', ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le ht.le)]
    congr 1
    have : rho s (y - c) * exp (l * (y - c)) = exp (l ^ 2 * s ^ 2 / 2) * rho s (y - (c + l * s ^ 2)) := by
      unfold rho; rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
    rw [div_mul_eq_mul_div, this]; ring
  unfold mean
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (by positivity) (rho_pos _ _).le)
    ((summable_rho s0 _).mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have r := theta_ratio hs hs c (c + l * s ^ 2)
  rw [div_self s0.ne', mul_one] at r
  calc _ = exp (l ^ 2 * s ^ 2 / 2) * (theta s (c + l * s ^ 2) / theta s c) := by unfold theta; ring
    _ ≤ exp (l ^ 2 * s ^ 2 / 2) * κ := by gcongr
    _ = _ := mul_comm ..

/-- The moment of the remainder of the rounding. -/
theorem coin_mgf (k : ℕ) (l : ℝ) : mean (roundCoin (k + 1)) (fun e => .ofReal (exp (l * (e / 2 ^ (k + 1))))) ≤
    .ofReal (exp (l / 2 ^ (k + 2) + l ^ 2 / 8)) := by
  rw [roundCoin, mean_map]
  set g : Fin (2 ^ (k + 1)) → ℝ≥0∞ := fun i =>
    .ofReal (exp (l * (((2 ^ (k + 1) / 2 - i.val : ℤ) : ℝ) / 2 ^ (k + 1)))) with hg
  have turn : mean (unif (Fin (2 ^ (k + 1)))) (fun i => g i.rev) = mean (unif (Fin (2 ^ (k + 1)))) g := by
    simp only [mean, PMF.uniformOfFintype_apply]
    exact Fin.revPerm.tsum_eq fun i => _ * g i
  have both (i : Fin (2 ^ (k + 1))) : g i + g i.rev ≤
      .ofReal (exp (l / 2 ^ (k + 2) + l ^ 2 / 8)) + .ofReal (exp (l / 2 ^ (k + 2) + l ^ 2 / 8)) := by
    have P0 : (0 : ℝ) < 2 ^ k := by positivity
    have half : (2 ^ (k + 1) / 2 : ℤ) = 2 ^ k := by rw [pow_succ]; exact Int.mul_ediv_cancel _ two_ne_zero
    have lt : (i.val : ℝ) + 1 ≤ 2 * 2 ^ k := by
      have : i.val + 1 ≤ 2 * 2 ^ k := (Nat.succ_le_of_lt i.2).trans_eq (pow_succ' 2 k)
      exact_mod_cast this
    have rev : ((i.rev.val : ℕ) : ℝ) = 2 * 2 ^ k - (i.val + 1) := by
      rw [Fin.val_rev, Nat.cast_sub i.2]; push_cast; ring
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 ^ k - i.val - 1 / 2) / (2 * 2 ^ k) := ⟨_, rfl⟩
    have small : x ^ 2 ≤ 1 / 4 := by
      have i0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have a : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ (by positivity)]; linarith
      have b : -(1 / 2) ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
      nlinarith
    have e1 : l * (((2 ^ (k + 1) / 2 - i.val : ℤ) : ℝ) / 2 ^ (k + 1)) = l / 2 ^ (k + 2) + l * x := by
      rw [half, hx]; push_cast; field_simp; ring
    have e2 : l * (((2 ^ (k + 1) / 2 - i.rev.val : ℤ) : ℝ) / 2 ^ (k + 1)) = l / 2 ^ (k + 2) + -(l * x) := by
      rw [half, hx]; push_cast; rw [rev]; field_simp; ring
    simp only [hg]
    rw [e1, e2, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have c := cosh_le_exp_half_sq (l * x)
    rw [cosh_eq] at c
    have m : exp ((l * x) ^ 2 / 2) ≤ exp (l ^ 2 / 8) := exp_le_exp.2 (by nlinarith [sq_nonneg l])
    have p := exp_pos (l / 2 ^ (k + 2))
    simp only [exp_add]
    nlinarith
  have two : mean (unif (Fin (2 ^ (k + 1)))) g + mean (unif (Fin (2 ^ (k + 1)))) g ≤
      .ofReal (exp (l / 2 ^ (k + 2) + l ^ 2 / 8)) + .ofReal (exp (l / 2 ^ (k + 2) + l ^ 2 / 8)) := by
    nth_rw 2 [← turn]
    rw [← mean_add]
    exact (mean_mono _ fun i _ => both i).trans_eq (mean_const ..)
  exact not_lt.1 fun h => absurd (ENNReal.add_lt_add h h) (not_lt.2 two)

/-- The moment of what one rounding adds, for any law near a discrete Gaussian on the fine grid. -/
theorem round_mgf {L : PMF ℤ} {sd θ : ℝ} {k : ℕ} (h : Engine.Near L sd (exp θ)) (hs : 2 ≤ sd / 2 ^ (k + 1)) (C : ℤ) (l : ℝ) :
    mean L (fun d => .ofReal (exp (l * (roundGrid (k + 1) C d - C / 2 ^ (k + 1))))) ≤
      .ofReal (exp (θ + 2 / 10 ^ 9 + l / 2 ^ (k + 2) + l ^ 2 * ((sd / 2 ^ (k + 1)) ^ 2 + 1 / 4) / 2)) := by
  have sd0 : 0 < sd := by
    have : 0 < sd / 2 ^ (k + 1) := by linarith
    exact (div_pos_iff_of_pos_right (by positivity)).1 this
  obtain ⟨s, es⟩ : ∃ s, s = sd / 2 ^ (k + 1) := ⟨_, rfl⟩
  have s2 : 2 ≤ s := es ▸ hs
  have dl : Engine.delta s ≤ 1 / 10 ^ 9 := (Gauss.delta_antitone two_pos s2).trans
    (Gauss.delta_two_le.trans (by
      calc (2 : ℝ) ^ (-112.9 : ℝ) ≤ 2 ^ (-((40 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ _ := by rw [rpow_neg (by norm_num), rpow_natCast]; norm_num))
  have mass (e y : ℤ) : roundedDraw L (k + 1) C (e, y) ≤
      .ofReal (exp (θ + 1 / 10 ^ 9)) * (roundCoin (k + 1) e * gauss s ((C + e) / 2 ^ (k + 1)) y) := by
    rw [Round.real_apply, Round.coin_apply]
    split_ifs
    · refine (h _).trans ?_
      rw [Round.exact_mass sd0, ← es, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [mul_left_comm]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) le_rfl
      linarith [Round.lg_le (s := s) (by linarith) ((C + e) / 2 ^ (k + 1)), Round.lg_zero sd0]
    · exact zero_le
  have inner (e : ℤ) : ∑' y : ℤ, gauss s ((C + e) / 2 ^ (k + 1)) y * ENNReal.ofReal (exp (l * (y - C / 2 ^ (k + 1)))) ≤
      .ofReal (κ * exp (l ^ 2 * s ^ 2 / 2)) * .ofReal (exp (l * (e / 2 ^ (k + 1)))) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul' (centre_mgf s2 ((C + e) / 2 ^ (k + 1)) l) le_rfl)
    rw [mean, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3; ring
  calc _ = mean (roundedDraw L (k + 1) C) fun v => .ofReal (exp (l * (v.2 - C / 2 ^ (k + 1)))) := by rw [roundedDraw, mean_map]; rfl
    _ ≤ ∑' e : ℤ, ∑' y : ℤ, .ofReal (exp (θ + 1 / 10 ^ 9)) * (roundCoin (k + 1) e *
          (gauss s ((C + e) / 2 ^ (k + 1)) y * ENNReal.ofReal (exp (l * (y - C / 2 ^ (k + 1)))))) := by
        rw [mean, ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun y => (mul_le_mul' (mass e y) le_rfl).trans_eq ?_
        simp only [mul_assoc]
    _ ≤ .ofReal (exp (θ + 1 / 10 ^ 9)) * (.ofReal (κ * exp (l ^ 2 * s ^ 2 / 2)) *
          mean (roundCoin (k + 1)) fun e => .ofReal (exp (l * (e / 2 ^ (k + 1))))) := by
        simp only [ENNReal.tsum_mul_left]
        refine mul_le_mul' le_rfl ?_
        rw [mean, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun e => (mul_le_mul' le_rfl (inner e)).trans_eq (mul_left_comm ..)
    _ ≤ _ := by
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (coin_mgf k l))).trans ?_
        have k0 := Wit.κ_pos
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le, ← es]
        refine ENNReal.ofReal_le_ofReal ?_
        have k1 : κ ≤ exp (1 / 10 ^ 9) := by rw [κ, add_comm]; exact add_one_le_exp _
        calc _ ≤ exp (θ + 1 / 10 ^ 9) * (exp (1 / 10 ^ 9) * exp (l ^ 2 * s ^ 2 / 2) * exp (l / 2 ^ (k + 2) + l ^ 2 / 8)) := by
              gcongr
          _ = _ := by simp only [← exp_add]; congr 1; ring

/-- The row of the samplers' table for each width. -/
def drawOf : Noise → NoiseDraw | .wide => .wide | .narrow => .narrow | .lock => .place | .flood => .two
theorem value_law (d : Noise) : (unif NoiseBytes).map d.value = NoiseDraw.noise (drawOf d) := by
  have e : NoiseDraw.weights (drawOf d) = chainWeights 19 (Tail.lastWeight d) := by cases d <;> rfl
  rw [← Text.chain_law (drawOf d) (by cases d <;> simp [drawOf]), e]
  exact congrArg (PMF.map · _) (funext fun u => Tail.value_eq d u)
theorem factor_small (d : Noise) : factor (drawOf d) ≤ 1 / 10 ^ 9 := by
  have a : (2 : ℝ) ^ (-104.04 : ℝ) ≤ 2 ^ (-((40 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have b : (2 : ℝ) ^ (-104.61 : ℝ) ≤ 2 ^ (-((40 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [rpow_neg (by norm_num) ((40 : ℕ) : ℝ), rpow_natCast] at a b
  cases d <;> simp only [factor, drawOf, Round.draws] <;> push_cast <;> norm_num at a b ⊢ <;> linarith
/-- The moment of the noise with its rounding. -/
theorem rounded_mgf (d : Noise) (C : ℤ) {l : ℝ} (hl : l ≤ 1) :
    mean (unif NoiseBytes) (fun u => .ofReal (exp (l * (roundGrid d.bits C (d.value u) - C / 2 ^ d.bits)))) ≤
      .ofReal (exp (1 / 10 ^ 8 + l ^ 2 * (most (drawOf d) ^ 2 + 1 / 4) / 2)) := by
  obtain ⟨k, ek, big⟩ : ∃ k, d.bits = k + 1 ∧ 40 ≤ k := by cases d <;> exact ⟨_, rfl, by norm_num⟩
  have eb : bits (drawOf d) = k + 1 := by rw [← ek]; cases d <;> rfl
  have range := Round.dev_range (drawOf d)
  have two := (Round.two_le_least (drawOf d)).trans range.1
  rw [NoiseDraw.deviation, eb] at range two
  have key := round_mgf (Round.chain_near (drawOf d)) two C l
  rw [← value_law, mean_map] at key
  rw [ek]
  refine key.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  have step : l / 2 ^ (k + 2) ≤ 1 / 10 ^ 9 := by
    have : (2 : ℝ) ^ 40 ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (by omega)
    rw [div_le_iff₀ (by positivity)]
    norm_num at this ⊢
    linarith
  have sq : (chainDeviation 13.2 (NoiseDraw.weights (drawOf d)) / 2 ^ (k + 1)) ^ 2 ≤ most (drawOf d) ^ 2 :=
    pow_le_pow_left₀ (by linarith) range.2 2
  have := mul_le_mul_of_nonneg_left sq (sq_nonneg l)
  linarith [factor_small d]
end Graupel.Luck.Quiet
