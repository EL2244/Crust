import LowerBounds.Reject.Hidden.Proof.Defs
import LowerBounds.Reject.Hidden.Proof.Orthogonal
import LowerBounds.Reject.Gauss.Proof.Tail
/-! # Seventeen signers -/
noncomputable section
namespace LowerBounds.Reject.Hidden
open MeasureTheory ProbabilityTheory Real Set
open Gauss (hell phi)
open scoped ENNReal

/-- Mills's ratio from below, on the left tail. -/
theorem tail_ge {K : ℝ} (hK : 1 ≤ K) : ENNReal.ofReal (K / (K ^ 2 + 1) * phi K) ≤ gaussianReal 0 1 (Iio (-K)) := by
  have key : ∀ y : ℝ, y * (y / (y ^ 2 + 1)) - (1 - y ^ 2) / (y ^ 2 + 1) ^ 2 = 1 - 2 / (y ^ 2 + 1) ^ 2 := fun y => by
    field_simp; ring
  have sym : gaussianReal 0 1 (Iio (-K)) = gaussianReal 0 1 (Ioi K) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg, Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1; ext y; simp
  have := Gauss.tail_eq (K := K) (fun y => y / (y ^ 2 + 1)) (fun y => (1 - y ^ 2) / (y ^ 2 + 1) ^ 2) (fun y _ => ?_)
    (by fun_prop) (fun y hy => ?_) (fun y hy => ?_)
  · rw [sym, ← this, ← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_Ioi fun y _ => ?_
    rw [key y, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
  · have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * y) y := by simpa using (hasDerivAt_pow 2 y).add_const 1
    exact HasDerivAt.congr_deriv ((hasDerivAt_id y).div h1 (by positivity)) (by congr 1; simp only [id]; ring)
  · have hy1 : 1 ≤ y := hK.trans (le_of_lt hy)
    rw [key y, sub_nonneg, div_le_one (by positivity)]; nlinarith [mul_le_mul hy1 hy1 zero_le_one (by linarith)]
  · exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (by linarith : 0 ≤ y) (sq_nonneg y)]⟩

/-- The deficit on a left tail where the shifted density, times the factor, stays under `ρ²`. -/
theorem deficit_ge {B M K ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (h : ∀ x < -K, M * tilt B x ≤ ρ ^ 2) :
    ENNReal.ofReal ((1 - ρ) ^ 2) * gaussianReal 0 1 (Iio (-K)) ≤ deficit B M := by
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono' measurableSet_Iio fun x hx => ENNReal.ofReal_le_ofReal ?_) (setLIntegral_le_lintegral _ _)
  have a := h x hx
  rw [if_pos (by nlinarith), hell, sqrt_one]
  have : √(M * tilt B x) ≤ ρ := sqrt_le_iff.2 ⟨h0, a⟩
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem theta_le {a : ℝ} (ha : 19 ≤ a) (g : ℤ → ℝ) (hg : ∀ k, g k = -a * k ^ 2) :
    ∑' k : ℤ, ENNReal.ofReal (exp (g k)) ≤ ENNReal.ofReal (1 + 3 / 10 ^ 8) := by
  have e : exp (-19) ≤ 1 / 10 ^ 8 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 8 ≤ 2.7 ^ 19 := by norm_num
      _ ≤ exp 1 ^ 19 := by gcongr; linarith [exp_one_gt_d9]
      _ = exp 19 := by rw [← exp_nat_mul]; norm_num
  have t : ∀ (k : ℤ) (n : ℕ), (n : ℝ) ≤ k ^ 2 → ENNReal.ofReal (exp (g k)) ≤ ENNReal.ofReal ((1 / 10 ^ 8) ^ n) := fun k n h =>
    ENNReal.ofReal_le_ofReal <| by
      calc exp (g k) ≤ exp (n * -19) := by rw [hg]; exact exp_le_exp.2 (by nlinarith [sq_nonneg (k : ℝ)])
        _ = exp (-19) ^ n := exp_nat_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le e n
  have G := hasSum_geometric_of_lt_one (r := 1 / 10 ^ 8) (by norm_num) (by norm_num)
  have G' := G.mul_left (1 / 10 ^ 8)
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 10 ^ 8) ^ n) + ∑' n : ℕ, ENNReal.ofReal (1 / 10 ^ 8 * (1 / 10 ^ 8) ^ n) := by
        refine add_le_add (ENNReal.tsum_le_tsum fun n => t _ n ?_) (ENNReal.tsum_le_tsum fun n => ?_)
        · push_cast; exact_mod_cast Nat.le_self_pow two_ne_zero n
        · rw [← pow_succ']
          refine t _ (n + 1) ?_
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast; nlinarith
    _ ≤ _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) G.summable,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) G'.summable, G.tsum_eq, G'.tsum_eq,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Periods up to 0.1 along up to 2,816 orthogonal directions have a spread under 1/10000 from the width 0.1 on. -/
theorem spread_le {d : ℕ} (P : Pattern d) (hm : P.m ≤ 2816) (hN : P.Narrow 0.1) {s : ℝ} (hs : 0.1 ≤ s) :
    P.spread s ≤ ENNReal.ofReal (1 / 10000) := by
  have hπ : (3.14 : ℝ) < π := pi_gt_d2
  have ha : 19 ≤ 2 * π ^ 2 * s ^ 2 / 0.1 ^ 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 : (3.14 : ℝ) ^ 2 ≤ π ^ 2 := by gcongr
    have h2 : (0.1 : ℝ) ^ 2 ≤ s ^ 2 := by gcongr
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  have h := (orthogonal_holds d P 0.1 s (by norm_num) hN).trans
    (pow_le_pow_left' (theta_le ha _ fun k => by ring) _)
  have b : (1 + 3 / 10 ^ 8 : ℝ) ^ P.m ≤ 1 + 1 / 10000 := by
    calc _ ≤ (1 + 3 / 10 ^ 8 : ℝ) ^ 2816 := pow_le_pow_right₀ (by norm_num) hm
      _ ≤ exp (3 / 10 ^ 8) ^ 2816 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (3 / 10 ^ 8 : ℝ)]) _
      _ = exp ((2816 : ℕ) * (3 / 10 ^ 8)) := (exp_nat_mul _ _).symm
      _ ≤ 1 / (1 - (2816 : ℕ) * (3 / 10 ^ 8)) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  rw [← ENNReal.ofReal_pow (by norm_num)] at h
  have h2 := h.trans (ENNReal.ofReal_le_ofReal b)
  rwa [ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, ENNReal.add_le_add_iff_left ENNReal.one_ne_top] at h2

theorem phi_ge : 6.26 / 10 ^ 15 ≤ phi 7.97 := by
  rw [Gauss.phi_eq]
  have h1 : √(2 * π) ≤ 2.5067 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d4]⟩
  have h2 : exp 32 ≤ 2.7182818286 ^ 32 := by
    rw [show (32 : ℝ) = (32 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
  have h3 : 1.5697 / 10 ^ 14 ≤ exp (-7.97 ^ 2 / 2) := by
    rw [show (-7.97 ^ 2 / 2 : ℝ) = 0.23955 - 32 by norm_num, exp_sub, le_div_iff₀ (exp_pos _)]
    have := add_one_le_exp (0.23955 : ℝ)
    have h4 : (1.5697 / 10 ^ 14 : ℝ) * 2.7182818286 ^ 32 ≤ 0.23955 + 1 := by norm_num
    nlinarith
  calc (6.26 / 10 ^ 15 : ℝ) ≤ 2.5067⁻¹ * (1.5697 / 10 ^ 14) := by norm_num
    _ ≤ _ := mul_le_mul (inv_anti₀ (by positivity) h1) h3 (by norm_num) (by positivity)

theorem attempts17_of (h : MixDeficit) : Attempts17 := by
  intro d t I _ μ _ P B0 M hB0 hP hM hN he
  by_contra hc
  have hM' : M ≤ 1.9102 := by
    by_contra h'
    exact hc (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (not_le.1 h').le 17))
  have key := (h d t I μ P B0 M 0.1 (1 / 10000) (1 / 10000) hP hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fun i => ⟨spread_le _ (hN i).1 (hN i).2 le_rfl, spread_le _ (hN i).1 (hN i).2 (by norm_num)⟩).trans he
  set B := B0 * √(1 - 0.1 ^ 2)
  have hB : 0.08318 ≤ B := by
    have : 0.99498 ≤ √(1 - 0.1 ^ 2) := le_sqrt_of_sq_le (by norm_num)
    simp only [B]; nlinarith
  have e : exp (-0.6664) ≤ 0.51389 := by
    have := sum_le_exp_of_nonneg (x := 0.6664) (by norm_num) 5
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ this
    simp only [Finset.sum_range_succ, Nat.factorial]; norm_num
  have low := deficit_ge (B := B) (M := M / ((1 - 1 / 10000) / (1 + 1 / 10000))) (K := 7.97) (ρ := 0.991) (by norm_num)
    (by norm_num) fun x hx => by
      have h1 : tilt B x ≤ 0.51389 := (exp_le_exp.2 (by nlinarith)).trans e
      have h2 : M / ((1 - 1 / 10000) / (1 + 1 / 10000)) ≤ 1.9106 := by rw [div_le_iff₀ (by norm_num)]; linarith
      calc _ ≤ 1.9106 * 0.51389 := mul_le_mul h2 h1 (exp_pos _).le (by norm_num)
        _ ≤ _ := by norm_num
  have all := (mul_le_mul_right ((mul_le_mul_right (tail_ge (K := 7.97) (by norm_num)) _).trans low) _).trans key
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at all
  nlinarith [phi_ge]

end LowerBounds.Reject.Hidden
