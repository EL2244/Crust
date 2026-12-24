import Common.Laws
import Common.Tools.GaussTheta
import Graupel.Proof.GammaTerm
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common.Gauss
noncomputable section
namespace Graupel.Proof.Gamma
open Classical Real
variable {f : ℝ → ℝ} {H ε : ℝ}

theorem rho_move (t t₀ : ℝ) : rho 2 t = rho 2 t₀ * exp (-(t₀ / 4) * (t - t₀) - 1 / 8 * (t - t₀) ^ 2) := by
  rw [rho, rho, ← exp_add]; congr 1; ring
theorem Between.weighted (h : Between f H ε) {t₀ : ℝ} (h₀ : |t₀| ≤ 43) : ∃ G m, 1 / 8 ≤ m ∧ m ≤ 1 / 8 + H ∧ ∀ t, |t| ≤ 43 →
    rho 2 t₀ * f t₀ * exp (G * (t - t₀) - (m + ε) * (t - t₀) ^ 2) ≤ rho 2 t * f t ∧
    rho 2 t * f t ≤ rho 2 t₀ * f t₀ * exp (G * (t - t₀) - (m - ε) * (t - t₀) ^ 2) := by
  obtain ⟨-, G, k, k0, k1, hk⟩ := h t₀ h₀
  refine ⟨-(t₀ / 4) + G, 1 / 8 + k, by linarith, by linarith, fun t ht => ⟨?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk t ht).1 (rho_pos ..).le)
    rw [rho_move t t₀, mul_mul_mul_comm, ← exp_add]; congr 2; ring
  · refine (mul_le_mul_of_nonneg_left (hk t ht).2 (rho_pos ..).le).trans_eq ?_
    rw [rho_move t t₀, mul_mul_mul_comm, ← exp_add]; congr 2; ring

theorem Between.peak (h : Between f H ε) (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n) : ∃ (z₀ : ℤ) (G G' m : ℝ), |(z₀ : ℝ) / n| ≤ 27 ∧
    1 / 8 ≤ m ∧ m ≤ 1 / 8 + H ∧ |G'| ≤ (m + ε) / n ∧
    (∀ t, |t| ≤ 27 → rho 2 t * f t ≤
      rho 2 (z₀ / n) * f (z₀ / n) * exp (G' * (t - z₀ / n) - (m - ε) * (t - z₀ / n) ^ 2)) ∧
    ∀ t, |t| ≤ 43 → rho 2 (z₀ / n) * f (z₀ / n) * exp (G * (t - z₀ / n) - (m + ε) * (t - z₀ / n) ^ 2) ≤ rho 2 t * f t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have inside {z : ℤ} (lo : -(27 * (n : ℤ)) ≤ z) (hi : z ≤ 27 * n) : |(z : ℝ) / n| ≤ 27 := by
    rw [abs_div, abs_of_pos n0, div_le_iff₀ n0, abs_le]
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  obtain ⟨z₀, hz, best⟩ := (Finset.Icc (-(27 * (n : ℤ))) (27 * n)).exists_max_image (fun z => rho 2 (z / n) * f (z / n))
    ⟨0, by simp⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.1 hz
  have h₀ := inside lo hi
  obtain ⟨G, m, m0, m1, hm⟩ := h.weighted (h₀.trans (by norm_num))
  have p : 0 ≤ rho 2 (z₀ / n) * f (z₀ / n) := mul_nonneg (rho_pos ..).le (h _ (h₀.trans (by norm_num))).1
  have μ : 0 ≤ (m + ε) / n := by positivity
  suffices ∃ G', |G'| ≤ (m + ε) / n ∧ ∀ t, |t| ≤ 27 → rho 2 t * f t ≤
      rho 2 (z₀ / n) * f (z₀ / n) * exp (G' * (t - z₀ / n) - (m - ε) * (t - z₀ / n) ^ 2) by
    obtain ⟨G', a, b⟩ := this
    exact ⟨z₀, G, G', m, h₀, m0, m1, a, b, fun t ht => (hm t ht).1⟩
  rcases p.eq_or_lt with zero | pos
  · exact ⟨0, by simpa using μ, fun t ht => (hm t (ht.trans (by norm_num))).2.trans_eq (by rw [← zero, zero_mul, zero_mul])⟩
  have step (d : ℤ) (d2 : (d : ℝ) ^ 2 = 1) (lo : -(27 * (n : ℤ)) ≤ z₀ + d) (hi : z₀ + d ≤ 27 * n) : G * d ≤ (m + ε) / n := by
    have := (hm _ ((inside lo hi).trans (by norm_num))).1.trans (best _ (Finset.mem_Icc.2 ⟨lo, hi⟩))
    rw [mul_le_iff_le_one_right pos, exp_le_one_iff, show (((z₀ + d : ℤ) : ℝ) / n - z₀ / n) = d / n by push_cast; ring,
      div_pow, d2, show G * (d / n) - (m + ε) * (1 / n ^ 2) = (G * d - (m + ε) / n) / n by field_simp,
      div_le_iff₀ n0] at this
    linarith
  have swap (G' : ℝ) (hG : ∀ t, |t| ≤ 27 → G * (t - z₀ / n) ≤ G' * (t - z₀ / n)) : ∀ t, |t| ≤ 27 → rho 2 t * f t ≤
      rho 2 (z₀ / n) * f (z₀ / n) * exp (G' * (t - z₀ / n) - (m - ε) * (t - z₀ / n) ^ 2) := fun t ht =>
    (hm t (ht.trans (by norm_num))).2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [hG t ht])) p)
  by_cases up : G ≤ (m + ε) / n
  · by_cases down : -((m + ε) / n) ≤ G
    · exact ⟨G, abs_le.2 ⟨down, up⟩, swap G fun _ _ => le_rfl⟩
    · have e : z₀ = -(27 * n) := by
        by_contra ne
        have := step (-1) (by norm_num) (by omega) (by omega)
        push_cast at this; exact down (by linarith)
      have e' : (z₀ : ℝ) / n = -27 := by rw [e]; push_cast; field_simp
      refine ⟨-((m + ε) / n), by rw [abs_neg, abs_of_nonneg μ], swap _ fun t ht => ?_⟩
      exact mul_le_mul_of_nonneg_right (not_le.1 down).le (by linarith [(abs_le.1 ht).1])
  · have e : z₀ = 27 * n := by
      by_contra ne
      have := step 1 (by norm_num) (by omega) (by omega)
      push_cast at this; exact up (by linarith)
    have e' : (z₀ : ℝ) / n = 27 := by rw [e]; push_cast; field_simp
    refine ⟨(m + ε) / n, by rw [abs_of_nonneg μ], swap _ fun t ht => ?_⟩
    exact mul_le_mul_of_nonpos_right (not_le.1 up).le (by linarith [(abs_le.1 ht).2])
end Graupel.Proof.Gamma
