import LowerBounds.Reject.AnyLaw.Covariance.Proof.JointMass
import LowerBounds.Reject.AnyLaw.Covariance.Proof.Line
/-! # The counts for checked inputs -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (Vec phi level)
open scoped ENNReal NNReal

theorem exp_neg_nat_le (k : ℕ) : exp (-k) ≤ 1 / 2.718 ^ k := by
  rw [exp_neg, ← one_div, ← mul_one (k : ℝ), exp_nat_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) k)

/-- The rest at the cut 8 is under `10^-4`. -/
theorem rest_joint_le {h s : ℝ} (hs : 101 ≤ s / (2 * h)) : rest 8 4 18 1 h s ≤ 0.0001 := by
  have r : (2.5 : ℝ) ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  have t1 : tail 4 ≤ 0.00004 := by
    refine (tail_le (by norm_num)).trans ?_
    have := exp_neg_nat_le 8
    rw [Gauss.phi_eq, div_le_iff₀ (Gauss.level_pos (by norm_num)), inv_mul_le_iff₀ (by positivity),
      show -(4 : ℝ) ^ 2 / 2 = -(8 : ℕ) by norm_num]
    refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right r (by unfold level; norm_num)))
    unfold level; norm_num
  have t2 : tail (18 - 8) / tail 8 ≤ 0.00001 := by
    rw [div_le_iff₀ (tail_pos 8)]
    refine (tail_le (by norm_num)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_tail (by norm_num)) (by norm_num)))
    have e : phi (18 - 8) = phi 8 * exp (-(18 : ℕ)) := by
      rw [Gauss.phi_eq, Gauss.phi_eq, mul_assoc, ← exp_add]; norm_num
    have := exp_neg_nat_le 18
    have p := Gauss.phi_pos 8
    rw [e, div_le_iff₀ (Gauss.level_pos (by norm_num))]
    refine (mul_le_mul_of_nonneg_left this p.le).trans ?_
    unfold level; norm_num; linarith
  have t3 : exp ((8 * 1) ^ 2 / 8) * (1 + 2 * 1 : ℝ) ^ (1 / 2 - s / (2 * h)) ≤ 0.00001 := by
    have e1 := Gauss.exp_nat_le 8
    have e2 : (1 + 2 * 1 : ℝ) ^ (1 / 2 - s / (2 * h)) ≤ (1 + 2 * 1) ^ (-(100 : ℕ) : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    rw [rpow_neg (by norm_num), rpow_natCast] at e2
    rw [show ((8 * 1) ^ 2 / 8 : ℝ) = (8 : ℕ) by norm_num]
    exact (mul_le_mul e1 e2 (by positivity) (by positivity)).trans (by norm_num)
  unfold rest; linarith

/-- One count, from a point of contact `A₀` of the line and bounds on the numbers there. -/
theorem checked_count (h1 : OnePiece) (h2 : CheckedInputs) {T N : ℕ} {D : Type} [MeasurableSpace D]
    {M : Test T D (Vec 11 256) (Vec 11 256)} {C : D → Matrix (Fin 256) (Fin 256) ℝ} (hM : M.Ok)
    (h65 : Mldsa65 M.toParties C) (hN : Narrow M.toParties) (hk : M.KeyFreeChecked (1 / 2 ^ 64)) {t p q l₀ A₀ m c : ℝ}
    (hT : 9 ≤ T) (hN0 : 0 < N) (ht : T ≤ t ^ 2) (ht0 : 0 ≤ t) (ht1 : t * 0.009338 < 1) (hp : p ≤ T * 0.020277 - 0.00077623)
    (hq : (8 * 0.00077623) ^ 2 / 8 + 0.00077623 * (T * 0.020277) ≤ q) (hA₀ : 1 ≤ A₀) (h0 : 0 < l₀)
    (hl₀ : l₀ * (A₀ + 4 * 0.00077623) ≤ level 8) (hpq : 2 * q * (l₀ + (8 + 1 / 8) / ((4 + 18) * 0.00077623)) ≤ p)
    (hm : m = l₀ * (p - 2 * q * l₀)) (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hy : 0 ≤ p * l₀ - q * l₀ ^ 2) (hc0 : 0 < c)
    (hc : 1 / c ≤ ∑ i ∈ Finset.range 12, (p * l₀ - q * l₀ ^ 2) ^ i / i.factorial)
    (hend : c * (1 - m / 2 * (A₀ / (A₀ + 4 * 0.00077623))) + c * (m / 2 / (A₀ * (A₀ + 4 * 0.00077623))) *
      (1 + (18 * 0.00077623) ^ 2) + 0.0001 ≤ (1 - t * 0.009338) ^ 2 * (10 / N)) : M.passHonest ≤ 10 / N := by
  have hT' : (9 : ℝ) ≤ T := by exact_mod_cast hT
  have hδ := tail_pos 8
  have hx : gain (T * (1 / 2 ^ 64)) (tail 8) ≤ t * 0.009338 := by
    refine (gain_tail_le _ (by norm_num)).trans ?_
    have e : Gauss.gain (T * (1 / 2 ^ 64)) 8 = √T * Gauss.gain (1 / 2 ^ 64) 8 := by
      rw [Gauss.gain, Gauss.gain, sqrt_mul (by linarith), mul_assoc]
    rw [e]
    exact mul_le_mul (sqrt_le_iff.2 ⟨ht0, ht⟩) Gauss.gain_eight (Gauss.gain_nonneg _ _) ht0
  have hexp : exp (-(p * l₀) + q * l₀ ^ 2) ≤ c := by
    rw [show -(p * l₀) + q * l₀ ^ 2 = -(p * l₀ - q * l₀ ^ 2) by ring, exp_neg, inv_le_comm₀ (exp_pos _) hc0, ← one_div]
    exact hc.trans (Real.sum_le_exp_of_nonneg hy 12)
  have hfrac : A₀ / (A₀ + 4 * 0.00077623) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have mass : ∀ d, ∫⁻ z, M.lowJoint (tail 8) d z ∂(Measure.pi fun _ => M.vol) ≤
      ENNReal.ofReal ((1 - t * 0.009338) ^ 2 * (10 / N)) := fun d => by
    obtain ⟨Ω, o0, o1, os, hU⟩ := joint_under h1 hM.1 h65 hN d (K := 8) (k₁ := 4) (k₂ := 18) (ν := 1) (h := 0.00077623)
      (by norm_num) (by norm_num) (by norm_num)
      ((div_le_one (by norm_num)).2 ((depth_le (by norm_num)).trans (by norm_num))) (by norm_num)
    have hsq : 49 / 256 * ∑ r, Ω r ^ 2 ≤ 0.00077623 * (T * 0.020277) := by
      rw [← os, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => by nlinarith [mul_le_mul_of_nonneg_right (o1 r) (o0 r)]
    refine (hU.le_line (mul_nonneg hc0.le (by nlinarith [mul_le_mul hm2 hfrac (by positivity) zero_le_two]))
      (by positivity) (rest_nonneg zero_le_one) fun A hA =>
        fall_le_line (by norm_num) (by norm_num) o0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rwa [os])
          (by linarith) (by linarith) h0 hl₀ hpq hm hm2 hexp hA).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hend))
    have := rest_joint_le (h := 0.00077623) (s := T * 0.020277) (by rw [le_div_iff₀ (by norm_num)]; linarith)
    linarith
  have main := h2 T D _ _ M _ _ hM (by norm_num) hk hδ (tail_le_one 8) (hx.trans_lt ht1)
  have := hM.1.2.1
  have kept : M.kept (M.lowJoint (tail 8)) ≤ ENNReal.ofReal ((1 - t * 0.009338) ^ 2 * (10 / N)) := by
    refine (lintegral_mono fun d => (lintegral_mono fun z => ?_).trans (mass d)).trans (by simp)
    exact mul_le_of_le_one_right' (ENNReal.coe_le_one_iff.2 (hM.1.2.2.2.2.2.2.2.2 d _))
  have pos : 0 < (1 - t * 0.009338) ^ 2 := pow_pos (sub_pos.2 ht1) 2
  have e : ENNReal.ofReal (10 / N) = 10 / N := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN0), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_mul pos.le, e] at kept
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 pos).ne' ENNReal.ofReal_ne_top).1
    (le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (main.trans kept))
  exact pow_le_pow_left₀ (sub_pos.2 ht1).le (by linarith) 2

theorem attemptsChecked_of (h1 : OnePiece) (h2 : CheckedInputs) : AttemptsChecked := by
  intro T N D _ M C hTN hM h65 hN hk
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hTN
  rcases hTN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine checked_count h1 h2 hM h65 hN hk (t := 3) (p := 0.18171) (q := 0.00014648) (l₀ := 8.096) (A₀ := 1)
      (c := 0.232) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by unfold level; norm_num) (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine checked_count h1 h2 hM h65 hN hk (t := 3.6056) (p := 0.26282) (q := 0.00020944) (l₀ := 7.7) (A₀ := 1.0515)
      (c := 0.1339) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold level; norm_num) (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine checked_count h1 h2 hM h65 hN hk (t := 4.1232) (p := 0.34393) (q := 0.0002724) (l₀ := 5.86) (A₀ := 1.3827)
      (c := 0.1346) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold level; norm_num) (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.AnyLaw.Covariance
