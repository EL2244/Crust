import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
/-! # Products of `sinh x / x`, and one sum of powers -/
noncomputable section
namespace Glaze.Game.Qty
open Real Finset Filter
open scoped Topology

/-- A product of nonnegative numbers is at most the power of a bound on their mean. -/
theorem prod_le_pow_of_sum {ι : Type} [Fintype ι] {z : ι → ℝ} {b : ℝ} (hb : 0 < b) (hz : ∀ i, 0 ≤ z i)
    (h : ∑ i, z i ≤ Fintype.card ι * b) : ∏ i, z i ≤ b ^ Fintype.card ι := by
  calc ∏ i, z i ≤ ∏ i, b * exp (z i / b - 1) := prod_le_prod₀ (fun i _ => hz i) fun i _ => by
        have := add_one_le_exp (z i / b - 1)
        rw [← div_le_iff₀' hb]; linarith
    _ = b ^ Fintype.card ι * exp ((∑ i, z i) / b - Fintype.card ι) := by
        rw [prod_mul_distrib, ← exp_sum, prod_const, card_univ, sum_sub_distrib, sum_div]; simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by rw [sub_nonpos, div_le_iff₀ hb]; exact h))

/-- `sinh x / x`, with the value one at zero. -/
def shc (x : ℝ) : ℝ := if x = 0 then 1 else sinh x / x

theorem shc_neg (x : ℝ) : shc (-x) = shc x := by simp [shc, neg_div_neg_eq]

/-- Euler's product. -/
theorem tendsto_shc (x : ℝ) : Tendsto (fun n : ℕ => ∏ j ∈ range n, (1 + x ^ 2 / (π * (j + 1)) ^ 2)) atTop (𝓝 (shc x)) := by
  unfold shc
  split_ifs with h
  · simp [h]
  have p : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have := (Complex.continuous_im.tendsto _).comp (Complex.tendsto_euler_sin_prod (x / π * Complex.I))
  rw [show (π * (x / π * Complex.I) : ℂ) = x * Complex.I by field_simp, Complex.sin_mul_I, ← Complex.ofReal_sinh] at this
  have := this.div_const x
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at this
  refine this.congr fun n => ?_
  have e (j : ℕ) : (1 - (x / π * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2 : ℂ) = ((1 + x ^ 2 / (π * (j + 1)) ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; rw [mul_pow, ← div_div]; ring
  simp only [Function.comp_apply, e]
  rw [← Complex.ofReal_prod, mul_right_comm, ← Complex.ofReal_mul, div_eq_iff h]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  ring

theorem shc_nonneg (x : ℝ) : 0 ≤ shc x := ge_of_tendsto' (tendsto_shc x) fun _ => prod_nonneg fun _ _ => by positivity

/-- For a fixed sum of squares, the product is largest for equal values. -/
theorem prod_shc_le {ι : Type} [Fintype ι] (a : ι → ℝ) (x : ℝ) (h : ∑ i, a i ^ 2 ≤ Fintype.card ι * x ^ 2) :
    ∏ i, shc (a i) ≤ shc x ^ Fintype.card ι := by
  refine le_of_tendsto_of_tendsto' (tendsto_finsetProd _ fun i _ => tendsto_shc (a i)) ((tendsto_shc x).pow _) fun n => ?_
  rw [Finset.prod_comm, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => by positivity) fun j _ =>
    prod_le_pow_of_sum (by positivity) (fun _ => by positivity) ?_
  rw [sum_add_distrib, ← sum_div, mul_add (Fintype.card ι : ℝ), ← mul_div_assoc]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  gcongr

theorem sum_range_rpow_le {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (n : ℕ) :
    ∑ j ∈ range (n + 1), ((j : ℝ) + 1) ^ (-(1 + p)) ≤ 1 + (1 - ((n : ℝ) + 1) ^ (-p)) / p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have a : (0 : ℝ) < n + 1 + 1 := by positivity
    have b := rpow_one_add_le_one_add_mul_self (s := -(n + 1 + 1 : ℝ)⁻¹)
      (neg_le_neg (inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))) p0.le p1
    rw [show (1 + -(n + 1 + 1 : ℝ)⁻¹) = (n + 1) / (n + 1 + 1) by field_simp; ring, div_rpow (by positivity) a.le,
      div_le_iff₀ (by positivity)] at b
    rw [rpow_neg a.le, rpow_add a, rpow_one, rpow_neg a.le]
    rw [rpow_neg (by positivity : (0 : ℝ) ≤ n + 1) p] at ih
    have u : (0 : ℝ) < (n + 1 : ℝ) ^ p := by positivity
    have v : (0 : ℝ) < (n + 1 + 1 : ℝ) ^ p := by positivity
    generalize (n + 1 : ℝ) ^ p = U at *
    generalize (n + 1 + 1 : ℝ) ^ p = V at *
    generalize (n + 1 + 1 : ℝ) = m at *
    have key : (m * V)⁻¹ ≤ (U⁻¹ - V⁻¹) / p := by
      have c : 0 < p * m⁻¹ := by positivity
      have : U * (1 + p * m⁻¹) ≤ V := by nlinarith [mul_pos (mul_pos c c) v]
      rw [le_div_iff₀ p0, le_sub_iff_add_le, inv_eq_one_div U, le_div_iff₀ u]
      calc _ = U * (1 + p * m⁻¹) / V := by field_simp; ring
        _ ≤ 1 := (div_le_one v).2 this
    calc _ ≤ 1 + (1 - U⁻¹) / p + (U⁻¹ - V⁻¹) / p := add_le_add ih key
      _ = _ := by ring

/-- The sum of `|m|^(-1 - p)` over nonzero integers. -/
theorem sum_int_rpow_le {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (F : Finset ℤ) : ∑ m ∈ F, |(m : ℝ)| ^ (-(1 + p)) ≤ 2 * (1 + 1 / p) := by
  have r (n : ℕ) : ∑ j ∈ range n, ((j : ℝ) + 1) ^ (-(1 + p)) ≤ 1 + 1 / p := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ) fun _ _ _ => by positivity).trans ((sum_range_rpow_le p0 p1 n).trans ?_)
    have : 0 ≤ ((n : ℝ) + 1) ^ (-p) := by positivity
    gcongr; linarith
  have s := (summable_of_sum_range_le (fun _ => by positivity) r).hasSum
  have t := Real.tsum_le_of_sum_range_le (fun _ => by positivity) r
  have s0 : HasSum (fun n : ℕ => |((n : ℤ) : ℝ)| ^ (-(1 + p))) (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(1 + p))) := by
    rw [← hasSum_nat_add_iff' 1]
    have a (j : ℕ) : |(j : ℝ) + 1| = j + 1 := abs_of_nonneg (by positivity)
    simpa [zero_rpow (show -p + -1 ≠ 0 by linarith), a] using s
  have s1 : HasSum (fun n : ℕ => |((-(n + 1) : ℤ) : ℝ)| ^ (-(1 + p))) (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(1 + p))) := by
    refine s.congr_fun fun n => ?_
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have := sum_le_hasSum F (fun _ _ => by positivity) (HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => |(m : ℝ)| ^ (-(1 + p))) s0 s1)
  linarith

end Glaze.Game.Qty
