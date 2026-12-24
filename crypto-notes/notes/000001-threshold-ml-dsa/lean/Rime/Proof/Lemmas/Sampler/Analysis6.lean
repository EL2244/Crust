import Rime.Proof.Lemmas.Sampler.CloseCore

open scoped BigOperators

namespace Rime.Lemmas.Sampler.Analysis
open Rime.Lemmas.Sampler.Close

theorem one_add_pow_le_three {η : ℝ} (hη : 0 ≤ η) (n : ℕ) (hn : (n : ℝ) * η ≤ 1) : (1 + η) ^ n ≤ 3 := by
  calc (1 + η) ^ n ≤ Real.exp η ^ n := by gcongr; linarith [Real.add_one_le_exp η]
    _ = Real.exp (n * η) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hn
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

theorem psi_above (n : ℕ) {D P η : ℝ} (hD : 0 < D) (hP : D ≤ P) (hup : P ≤ D * (1 + η)) (hη : 0 ≤ η)
    (hn : (n : ℝ) * η ≤ 1) :
    D * psiN (n + 2) (P / D) ≤ 3 / 2 * ((n : ℝ) + 2) ^ 2 * η ^ 2 * D := by
  set r := P / D with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hD]; linarith
  have hr2 : r ≤ 1 + η := by rw [hr, div_le_iff₀ hD]; linarith
  have hq := psiN_le_quad (by linarith : (0 : ℝ) ≤ r) n
  rw [max_eq_right hr1] at hq
  have h1 : (r - 1) ^ 2 ≤ η ^ 2 := by nlinarith
  have h2 : r ^ n ≤ 3 := (pow_le_pow_left₀ (by linarith) hr2 n).trans (one_add_pow_le_three hη n hn)
  have h3 : ((n : ℝ) + 2) * (n + 1) / 2 ≤ ((n : ℝ) + 2) ^ 2 / 2 := by nlinarith
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  calc D * psiN (n + 2) r ≤ D * (((n : ℝ) + 2) * (n + 1) / 2 * (r - 1) ^ 2 * r ^ n) :=
        mul_le_mul_of_nonneg_left hq hD.le
    _ ≤ D * (((n : ℝ) + 2) ^ 2 / 2 * η ^ 2 * 3) := by
        gcongr
    _ = 3 / 2 * ((n : ℝ) + 2) ^ 2 * η ^ 2 * D := by ring

theorem psi_point_lin (n : ℕ) {D P η δ : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hup : P ≤ D * (1 + η)) (hη : 0 ≤ η)
    (hn : (n : ℝ) * η ≤ 1) (hlo : D - P ≤ δ) (hδ : 0 ≤ δ) :
    D * psiN (n + 2) (P / D) ≤ 3 / 2 * ((n : ℝ) + 2) ^ 2 * η ^ 2 * D + ((n : ℝ) + 2) * δ := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  by_cases hPD : D ≤ P
  · have := psi_above n hD hPD hup hη hn
    nlinarith
  · push Not at hPD
    have hr0 : 0 ≤ P / D := div_nonneg hP hD.le
    have hr1 : P / D ≤ 1 := by rw [div_le_one hD]; exact hPD.le
    have hl := psiN_le_lin (n + 2) hr0 hr1
    have e : D * (((n + 2 : ℕ) : ℝ) * (1 - P / D)) = ((n : ℝ) + 2) * (D - P) := by
      push_cast; field_simp
    have : D * psiN (n + 2) (P / D) ≤ ((n : ℝ) + 2) * (D - P) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hl hD.le
    have : 0 ≤ 3 / 2 * ((n : ℝ) + 2) ^ 2 * η ^ 2 * D := by positivity
    nlinarith

theorem psi_point_quad (n : ℕ) {D P η δ : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hup : P ≤ D * (1 + η)) (hη : 0 ≤ η)
    (hn : (n : ℝ) * η ≤ 1) (hlo : D - P ≤ δ) :
    D * psiN (n + 2) (P / D) ≤ 3 / 2 * ((n : ℝ) + 2) ^ 2 * η ^ 2 * D + ((n : ℝ) + 2) ^ 2 / 2 * δ ^ 2 / D := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  by_cases hPD : D ≤ P
  · have := psi_above n hD hPD hup hη hn
    have : 0 ≤ ((n : ℝ) + 2) ^ 2 / 2 * δ ^ 2 / D := by positivity
    linarith
  · push Not at hPD
    have hr0 : 0 ≤ P / D := div_nonneg hP hD.le
    have hr1 : P / D ≤ 1 := by rw [div_le_one hD]; exact hPD.le
    have hq := psiN_le_quad hr0 n
    rw [max_eq_left hr1, one_pow, mul_one] at hq
    have hδ : (D - P) ^ 2 ≤ δ ^ 2 := by nlinarith
    have e : D * (P / D - 1) ^ 2 = (D - P) ^ 2 / D := by field_simp; ring
    have h3 : ((n : ℝ) + 2) * (n + 1) / 2 ≤ ((n : ℝ) + 2) ^ 2 / 2 := by nlinarith
    have : D * psiN (n + 2) (P / D) ≤ ((n : ℝ) + 2) ^ 2 / 2 * δ ^ 2 / D := by
      calc D * psiN (n + 2) (P / D) ≤ D * (((n : ℝ) + 2) * (n + 1) / 2 * (P / D - 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hq hD.le
        _ = ((n : ℝ) + 2) * (n + 1) / 2 * (D * (P / D - 1) ^ 2) := by ring
        _ = ((n : ℝ) + 2) * (n + 1) / 2 * ((D - P) ^ 2 / D) := by rw [e]
        _ ≤ ((n : ℝ) + 2) ^ 2 / 2 * (δ ^ 2 / D) := by gcongr
        _ = ((n : ℝ) + 2) ^ 2 / 2 * δ ^ 2 / D := by ring
    have : 0 ≤ 3 / 2 * ((n : ℝ) + 2) ^ 2 * η ^ 2 * D := by positivity
    linarith

theorem sum_Icc_even (f : ℤ → ℝ) (hf : ∀ y, f (-y) = f y) (G : ℕ) :
    ∑ y ∈ Finset.Icc (-(G : ℤ)) G, f y = f 0 + 2 * ∑ g ∈ Finset.Icc 1 G, f g := by
  induction G with
  | zero => simp
  | succ G ih =>
    have hs : Finset.Icc (-((G + 1 : ℕ) : ℤ)) ((G + 1 : ℕ) : ℤ) =
        insert (-((G + 1 : ℕ) : ℤ)) (insert ((G + 1 : ℕ) : ℤ) (Finset.Icc (-(G : ℤ)) G)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_Icc_succ_top (by omega), hf]
    push_cast; ring

end Rime.Lemmas.Sampler.Analysis
