import Moulin.Proof.Renyi.AdStepBase
import Moulin.Proof.Renyi.AdStepNumDefs

open Finset

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.StepP

namespace NumC

lemma exp_le5 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 5) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, abs_of_nonneg h0] at h
  norm_num at h
  have := (abs_le.1 h).2
  nlinarith [pow_nonneg h0 5]

lemma exp_ge5 {x : ℝ} (h0 : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg h0 5
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_neg_le5 {y : ℝ} (h0 : 0 ≤ y) :
    Real.exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) := by
  have h := exp_ge5 h0
  have hp : 0 < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by positivity
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hp h

lemma exp_ge_tangent (y y0 : ℝ) : Real.exp y0 * (1 + (y - y0)) ≤ Real.exp y := by
  have := Real.add_one_le_exp (y - y0)
  have h : Real.exp y = Real.exp y0 * Real.exp (y - y0) := by rw [← Real.exp_add]; ring_nf
  rw [h]
  nlinarith [Real.exp_pos y0]

end NumC

namespace NumH

open Moulin.Proof.Renyi.Ad.StepP.NumC

def C (bb : ℝ) : Prop := 0 < bb ∧ 30 * bb ^ 2 * (161 / 160) ≤ 297 / 2500

def G (x bb : ℝ) : Prop := 0 < x ∧ x ≤ 369 / 500 ∧ x * Real.exp (9 * bb) ≤ 99 / 100

lemma C.sq_le {bb : ℝ} (h : C bb) : bb ^ 2 ≤ 396 / 100625 := by
  have := h.2; nlinarith

lemma C.le {bb : ℝ} (h : C bb) : bb ≤ 6274 / 100000 := by
  have h1 := h.sq_le
  nlinarith [h.1]

lemma G.le_exp {x bb : ℝ} (h : G x bb) : x ≤ 99 / 100 * Real.exp (-(9 * bb)) := by
  have h3 := h.2.2
  have he : Real.exp (9 * bb) * Real.exp (-(9 * bb)) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-(9 * bb))
  nlinarith

lemma eb_star : (13421 / 10000 : ℝ) ≤ Real.exp (9 * (327 / 10000)) := by
  refine le_trans ?_ (exp_ge5 (by norm_num)); norm_num

theorem gam_b {bb x : ℝ} (hC : C bb) (hG : G x bb) : x * bb / (1 - x) ≤ 922 / 10000 := by
  have hxe := hG.le_exp
  obtain ⟨hx0, hx1, -⟩ := hG
  have hb0 := hC.1
  have h1x : 0 < 1 - x := by linarith
  rcases le_or_gt bb (327 / 10000) with hb | hb
  ·
    rw [div_le_iff₀ h1x]
    have : x * bb ≤ 369 / 500 * (327 / 10000) := mul_le_mul hx1 hb hb0.le (by norm_num)
    nlinarith
  ·
    have hE := exp_ge_tangent (9 * bb) (9 * (327 / 10000))
    have hE0 := eb_star
    set E := Real.exp (9 * bb)
    have hEpos : 0 < E := Real.exp_pos _
    have hEinv : Real.exp (-(9 * bb)) = E⁻¹ := by rw [Real.exp_neg]
    rw [hEinv] at hxe
    have hxE : x * E ≤ 99 / 100 := by
      have := mul_le_mul_of_nonneg_right hxe hEpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hEpos.ne', mul_one] at this
    have hE1 : 13421 / 10000 * (1 + (9 * bb - 9 * (327 / 10000))) ≤ E := by
      refine le_trans ?_ hE
      exact mul_le_mul_of_nonneg_right hE0 (by linarith)
    rw [div_le_iff₀ h1x]
    have key : 99 / 100 * (bb + 922 / 10000) ≤ 922 / 10000 * E := by nlinarith
    have : x * (bb + 922 / 10000) ≤ 922 / 10000 := by
      have h2 : x * (bb + 922 / 10000) * E ≤ 99 / 100 * (bb + 922 / 10000) := by
        have := mul_le_mul_of_nonneg_right hxE (by linarith : (0 : ℝ) ≤ bb + 922 / 10000)
        linarith
      by_contra hc
      push_neg at hc
      nlinarith
    nlinarith

lemma expo_dec {bb c : ℝ} (hb : 327 / 10000 ≤ bb) (hb1 : bb ≤ 6274 / 100000) (hc0 : 0 ≤ c)
    (hc : c ≤ 40) : -(9 * bb) + c * bb ^ 2 ≤ -(9 * (327 / 10000)) + c * (327 / 10000) ^ 2 := by
  have h : (-(9 * bb) + c * bb ^ 2) - (-(9 * (327 / 10000)) + c * (327 / 10000) ^ 2) =
      (bb - 327 / 10000) * (c * (bb + 327 / 10000) - 9) := by ring
  have h2 : c * (bb + 327 / 10000) - 9 ≤ 0 := by nlinarith
  nlinarith

lemma xexp_le {bb x c qa qb : ℝ} (hC : C bb) (hG : G x bb) (hc0 : 0 ≤ c) (hc : c ≤ 40)
    (hA : 369 / 500 * Real.exp (c * (327 / 10000) ^ 2) ≤ qa)
    (hB : 99 / 100 * Real.exp (-(9 * (327 / 10000)) + c * (327 / 10000) ^ 2) ≤ qb) :
    x * Real.exp (c * bb ^ 2) ≤ max qa qb := by
  have hxe := hG.le_exp
  obtain ⟨hx0, hx1, -⟩ := hG
  have hb1 := hC.le
  rcases le_or_gt bb (327 / 10000) with hb | hb
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans (mul_le_mul hx1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)) hA
    have : bb ^ 2 ≤ (327 / 10000) ^ 2 := pow_le_pow_left₀ hC.1.le hb 2
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ hB
    calc x * Real.exp (c * bb ^ 2) ≤ 99 / 100 * Real.exp (-(9 * bb)) * Real.exp (c * bb ^ 2) :=
          mul_le_mul_of_nonneg_right hxe (Real.exp_pos _).le
      _ = 99 / 100 * Real.exp (-(9 * bb) + c * bb ^ 2) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (expo_dec hb.le hb1 hc0 hc)) (by norm_num)

theorem q_b {bb x : ℝ} (hC : C bb) (hG : G x bb) : x * Real.exp (39 * bb ^ 2 / 2) ≤ 7536 / 10000 := by
  have h := xexp_le (c := 39 / 2) (qa := 7536 / 10000) (qb := 7536 / 10000) hC hG (by norm_num)
    (by norm_num) ?_ ?_
  · rw [max_self] at h; convert h using 3; ring
  · refine le_trans (mul_le_mul_of_nonneg_left (exp_le5 (by norm_num) (by norm_num)) (by norm_num)) ?_
    norm_num
  · have e : -(9 * (327 / 10000 : ℝ)) + 39 / 2 * (327 / 10000) ^ 2 ≤ -(2734488 / 10000000) := by
      norm_num
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e) (by norm_num)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (exp_neg_le5 (by norm_num)) (by norm_num)) ?_
    norm_num

theorem q2_b {bb x : ℝ} (hC : C bb) (hG : G x bb) :
    x * Real.exp (bb ^ 2 * (39 + 40 * (161 / 160)) / 2) ≤ 77 / 100 := by
  have h := xexp_le (c := 317 / 8) (qa := 77 / 100) (qb := 77 / 100) hC hG (by norm_num)
    (by norm_num) ?_ ?_
  · rw [max_self] at h; convert h using 3; ring
  · refine le_trans (mul_le_mul_of_nonneg_left (exp_le5 (by norm_num) (by norm_num)) (by norm_num)) ?_
    norm_num
  · have e : -(9 * (327 / 10000 : ℝ)) + 317 / 8 * (327 / 10000) ^ 2 ≤ -(2519293 / 10000000) := by
      norm_num
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e) (by norm_num)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (exp_neg_le5 (by norm_num)) (by norm_num)) ?_
    norm_num

theorem r_b {bb x : ℝ} (hC : C bb) (hG : G x bb) : x * Real.exp (5 * bb) ≤ 8692 / 10000 := by
  have hxe := hG.le_exp
  obtain ⟨hx0, hx1, -⟩ := hG
  have hb0 := hC.1
  rcases le_or_gt bb (327 / 10000) with hb | hb
  · refine le_trans (mul_le_mul hx1 (Real.exp_le_exp.2 (by linarith : 5 * bb ≤ 5 * (327 / 10000)))
      (Real.exp_pos _).le (by norm_num)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le5 (by norm_num) (by norm_num)) (by norm_num)) ?_
    norm_num
  · calc x * Real.exp (5 * bb) ≤ 99 / 100 * Real.exp (-(9 * bb)) * Real.exp (5 * bb) :=
          mul_le_mul_of_nonneg_right hxe (Real.exp_pos _).le
      _ = 99 / 100 * Real.exp (-(4 * bb)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 99 / 100 * Real.exp (-(4 * (327 / 10000))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
      _ ≤ 99 / 100 * (1 / (1 + 4 * (327 / 10000) + (4 * (327 / 10000)) ^ 2 / 2 +
            (4 * (327 / 10000)) ^ 3 / 6 + (4 * (327 / 10000)) ^ 4 / 24)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le5 (by norm_num)) (by norm_num)
      _ ≤ 8692 / 10000 := by norm_num

theorem geo {bb : ℝ} (hC : C bb) : (161 / 160) * bb ^ 2 ≤ 99 / 25000 ∧
    (161 / 160) * bb ^ 2 ≤ (6293 / 100000) ^ 2 ∧
    (16716 / 1000) ^ 2 * (161 / 160) ≤ (84 / 5 - bb / 2) ^ 2 ∧ bb / 2 ≤ 84 / 5 ∧ bb ≤ 9 / 2 := by
  have h1 := hC.sq_le
  have h2 := hC.le
  refine ⟨by nlinarith, by nlinarith, ?_, by linarith, by linarith⟩
  have h3 : (1676863 / 100000 : ℝ) ≤ 84 / 5 - bb / 2 := by linarith
  have h4 := pow_le_pow_left₀ (by norm_num) h3 2
  nlinarith

theorem gam_num : (369 / 500 : ℝ) / (1 - 369 / 500) ≤ 141 / 50 := by norm_num

theorem epsi_le : Epsi (8972 / 1000) (6293 / 100000) ≤
    39895 / 100000 * (6293 / 100000 / ((8972 / 1000) ^ 2 - (6293 / 100000) ^ 2 / 4)) *
      (1 / (2 ^ 57 * (1 + 4571 / 10000 + (4571 / 10000) ^ 2 / 2 + (4571 / 10000) ^ 3 / 6))) := by
  unfold Epsi
  have hE : Real.exp (8972 / 1000 * (6293 / 100000) / 2 - (8972 / 1000) ^ 2 / 2 - (6293 / 100000) ^ 2 / 8) ≤
      1 / (2 ^ 57 * (1 + 4571 / 10000 + (4571 / 10000) ^ 2 / 2 + (4571 / 10000) ^ 3 / 6)) := by
    have := exp_neg_le (x := -(8972 / 1000 * (6293 / 100000) / 2 - (8972 / 1000) ^ 2 / 2 -
      (6293 / 100000) ^ 2 / 8)) (y := 4571 / 10000) 57 (by norm_num) (by norm_num)
    rwa [neg_neg] at this
  have hA : (0 : ℝ) ≤ 6293 / 100000 / ((8972 / 1000) ^ 2 - (6293 / 100000) ^ 2 / 4) := by norm_num
  exact mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le hA) hE (Real.exp_pos _).le
    (by norm_num)

theorem epsiSq_le : EpsiSq (8972 / 1000) (6293 / 100000) ≤
    2 * (39895 / 100000) * ((6293 / 100000) ^ 2 / (8972 / 1000 * (8972 / 1000 - 6293 / 100000 / 2) *
      (8972 / 1000 - 3 * (6293 / 100000) / 2))) *
      (1 / (2 ^ 56 * (1 + 5857 / 10000 + (5857 / 10000) ^ 2 / 2 + (5857 / 10000) ^ 3 / 6))) := by
  unfold EpsiSq
  have hE : Real.exp (3 * (8972 / 1000) * (6293 / 100000) / 2 - (8972 / 1000) ^ 2 / 2 -
      (6293 / 100000) ^ 2 / 8) ≤
      1 / (2 ^ 56 * (1 + 5857 / 10000 + (5857 / 10000) ^ 2 / 2 + (5857 / 10000) ^ 3 / 6)) := by
    have := exp_neg_le (x := -(3 * (8972 / 1000) * (6293 / 100000) / 2 - (8972 / 1000) ^ 2 / 2 -
      (6293 / 100000) ^ 2 / 8)) (y := 5857 / 10000) 56 (by norm_num) (by norm_num)
    rwa [neg_neg] at this
  have hA : (0 : ℝ) ≤ (6293 / 100000) ^ 2 / (8972 / 1000 * (8972 / 1000 - 6293 / 100000 / 2) *
      (8972 / 1000 - 3 * (6293 / 100000) / 2)) := by norm_num
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hA) hE (Real.exp_pos _).le (by norm_num)
  linarith [inv_sqrt_two_pi_le]

theorem pt_le : Pt (16716 / 1000) ≤ 39895 / 100000 * (1 / (16716 / 1000)) *
    (1 / (2 ^ 201 * (1 + 3897 / 10000 + (3897 / 10000) ^ 2 / 2 + (3897 / 10000) ^ 3 / 6))) := by
  unfold Pt
  have hE : Real.exp (-(16716 / 1000) ^ 2 / 2) ≤
      1 / (2 ^ 201 * (1 + 3897 / 10000 + (3897 / 10000) ^ 2 / 2 + (3897 / 10000) ^ 3 / 6)) := by
    have := exp_neg_le (x := (16716 / 1000) ^ 2 / 2) (y := 3897 / 10000) 201 (by norm_num) (by norm_num)
    rw [neg_div]; exact this
  exact mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le (by norm_num)) hE
    (Real.exp_pos _).le (by norm_num)

theorem psi1_num : ((369 / 500 : ℝ) / (1 - 369 / 500)) ^ 2 * EpsiSq (8972 / 1000) (6293 / 100000) ≤
    (1 / 2 ^ 35) ^ 2 :=
  le_trans (mul_le_mul_of_nonneg_left epsiSq_le (by positivity)) (by norm_num)

theorem mu1_num : (369 / 500 : ℝ) / (1 - 369 / 500) * Epsi (8972 / 1000) (6293 / 100000) ≤
    1 / 2 ^ 66 :=
  le_trans (mul_le_mul_of_nonneg_left epsi_le (by norm_num)) (by norm_num)

theorem om_num : (1 + 1 / 2 ^ 20 : ℝ) * (1 + (161 / 160) * (922 / 10000) ^ 2 / (1 - 99 / 25000)) +
    (1 + 2 ^ 20) * (1 / 2 ^ 35) ^ 2 ≤ (10045 / 10000) ^ 2 := by norm_num

lemma exp_small1 : Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 : ℝ) ≤ 1 / 2 ^ 43 := by
  have := exp_neg_le (x := -(-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 : ℝ)) (y := 0) 43 le_rfl (by norm_num)
  rw [neg_neg] at this
  exact this.trans (by norm_num)

lemma exp_small2 : Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2 : ℝ) ≤
    1 / 2 ^ 29 := by
  have := exp_neg_le (x := -(-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2 : ℝ))
    (y := 0) 29 le_rfl (by norm_num)
  rw [neg_neg] at this
  exact this.trans (by norm_num)

theorem m1c_num (ρ0 : ℝ) (h0 : 0 ≤ ρ0) (h1 : ρ0 ≤ 1 / 2 ^ 40) :
    369 / 500 * Epsi (8972 / 1000) (6293 / 100000) +
      2 * ρ0 * (99 / 100) * Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2) ≤ 33 / 50 / 2 ^ 69 := by
  have a := mul_le_mul_of_nonneg_left epsi_le (by norm_num : (0 : ℝ) ≤ 369 / 500)
  have b : 2 * ρ0 * (99 / 100) * Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2) ≤
      2 * (1 / 2 ^ 40) * (99 / 100) * (1 / 2 ^ 43) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) exp_small1
      (Real.exp_pos _).le (by norm_num)
  have c : 369 / 500 * (39895 / 100000 * (6293 / 100000 / ((8972 / 1000) ^ 2 - (6293 / 100000) ^ 2 / 4)) *
      (1 / (2 ^ 57 * (1 + 4571 / 10000 + (4571 / 10000) ^ 2 / 2 + (4571 / 10000) ^ 3 / 6)))) +
      2 * (1 / 2 ^ 40) * (99 / 100) * (1 / 2 ^ 43) ≤ (33 / 50 / 2 ^ 69 : ℝ) := by norm_num
  linarith

theorem m2c_num (ρ0 : ℝ) (h0 : 0 ≤ ρ0) (h1 : ρ0 ≤ 1 / 2 ^ 40) :
    (1 + 1 / 2 ^ 30) * ((369 / 500) ^ 2 * EpsiSq (8972 / 1000) (6293 / 100000)) +
      (1 + 2 ^ 30) * (2 * ρ0 * (99 / 100) *
        Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2)) ^ 2 ≤
      (1 / 2 ^ 37) ^ 2 := by
  have a := mul_le_mul_of_nonneg_left epsiSq_le (by norm_num : (0 : ℝ) ≤ (369 / 500) ^ 2)
  have b0 : 0 ≤ 2 * ρ0 * (99 / 100) *
      Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2) := by positivity
  have b : 2 * ρ0 * (99 / 100) *
      Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2) ≤
      2 * (1 / 2 ^ 40) * (99 / 100) * (1 / 2 ^ 29) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) exp_small2
      (Real.exp_pos _).le (by norm_num)
  have b2 := pow_le_pow_left₀ b0 b 2
  have c : (1 + 1 / 2 ^ 30) * ((369 / 500) ^ 2 * (2 * (39895 / 100000) * ((6293 / 100000) ^ 2 /
      (8972 / 1000 * (8972 / 1000 - 6293 / 100000 / 2) * (8972 / 1000 - 3 * (6293 / 100000) / 2))) *
      (1 / (2 ^ 56 * (1 + 5857 / 10000 + (5857 / 10000) ^ 2 / 2 + (5857 / 10000) ^ 3 / 6))))) +
      (1 + 2 ^ 30) * (2 * (1 / 2 ^ 40) * (99 / 100) * (1 / 2 ^ 29)) ^ 2 ≤ ((1 / 2 ^ 37) ^ 2 : ℝ) := by
    norm_num
  nlinarith

theorem m1r_num : (7536 / 10000 : ℝ) / (1 - 7536 / 10000) + (8692 / 10000) ^ 41 / (1 - 8692 / 10000) +
    (99 / 100) ^ 2 / (1 - 99 / 100) * Real.exp (-(5 * (5 / 2)) + (5 / 2) ^ 2 / 2) ≤ 16 / 5 := by
  have hE : Real.exp (-(5 * (5 / 2)) + (5 / 2) ^ 2 / 2 : ℝ) ≤ 1 / 2 ^ 13 := by
    have := exp_neg_le (x := -(-(5 * (5 / 2)) + (5 / 2) ^ 2 / 2 : ℝ)) (y := 0) 13 le_rfl (by norm_num)
    rw [neg_neg] at this; exact this.trans (by norm_num)
  have := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ (99 / 100) ^ 2 / (1 - 99 / 100))
  have c : (7536 / 10000 : ℝ) / (1 - 7536 / 10000) + (8692 / 10000) ^ 41 / (1 - 8692 / 10000) +
      (99 / 100) ^ 2 / (1 - 99 / 100) * (1 / 2 ^ 13) ≤ 16 / 5 := by norm_num
  linarith

theorem m2r_num : (77 / 100 : ℝ) / (1 - 77 / 100) + (8692 / 10000) ^ 41 / (1 - 8692 / 10000) +
    (99 / 100) ^ 2 / (1 - 99 / 100) * Real.exp (-(5 * (5 / 2)) + (5 / 2) ^ 2 * (1 + 161 / 160) / 2) ≤
    4 := by
  have hE : Real.exp (-(5 * (5 / 2)) + (5 / 2) ^ 2 * (1 + 161 / 160) / 2 : ℝ) ≤ 1 / 2 ^ 8 := by
    have := exp_neg_le (x := -(-(5 * (5 / 2)) + (5 / 2) ^ 2 * (1 + 161 / 160) / 2 : ℝ)) (y := 0) 8
      le_rfl (by norm_num)
    rw [neg_neg] at this; exact this.trans (by norm_num)
  have := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ (99 / 100) ^ 2 / (1 - 99 / 100))
  have c : (77 / 100 : ℝ) / (1 - 77 / 100) + (8692 / 10000) ^ 41 / (1 - 8692 / 10000) +
      (99 / 100) ^ 2 / (1 - 99 / 100) * (1 / 2 ^ 8) ≤ 4 := by norm_num
  linarith

theorem m1t_num : 4 * Pt (16716 / 1000) ≤ 1 / 2 ^ 204 :=
  le_trans (mul_le_mul_of_nonneg_left pt_le (by norm_num)) (by norm_num)

theorem m2t_num : 8 * Pt (16716 / 1000) ≤ (7 / 10 / 2 ^ 101) ^ 2 :=
  le_trans (mul_le_mul_of_nonneg_left pt_le (by norm_num)) (by norm_num)

end NumH

end Moulin.Proof.Renyi.Ad.StepP
