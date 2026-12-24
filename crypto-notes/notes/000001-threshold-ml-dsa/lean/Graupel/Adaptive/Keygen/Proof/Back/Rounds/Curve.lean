import Graupel.Proof.IdealKeygen.GammaCut
open Common.Gauss Common.Hop.Key Graupel.Rejection
/-! # The way back: weights of small curvature on a box of size 52

The definitions and the first lemmas are those of Graupel/Proof/GammaTerm and GammaMain, on a wider box. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Round
open Classical Real Function Common
open Graupel.Proof.Gamma (log_near rho_move weight_le slope_pos coin_eq sum_update shows)
open Graupel.Proof.Sign (Engine)
open scoped ENNReal

def Between (f : ℝ → ℝ) (H ε : ℝ) : Prop := ∀ t₀, |t₀| ≤ 52 → 0 ≤ f t₀ ∧ ∃ G h, 0 ≤ h ∧ h ≤ H ∧ ∀ t, |t| ≤ 52 →
  f t₀ * exp (G * (t - t₀) - (h + ε) * (t - t₀) ^ 2) ≤ f t ∧ f t ≤ f t₀ * exp (G * (t - t₀) - (h - ε) * (t - t₀) ^ 2)
variable {f f' : ℝ → ℝ} {H H' ε ε' A b β : ℝ}
theorem Between.congr (h : Between f H ε) (e : ∀ t, |t| ≤ 52 → f' t = f t) : Between f' H ε := fun t₀ h₀ => by
  obtain ⟨p, G, k, k0, k1, hk⟩ := h t₀ h₀
  exact ⟨e t₀ h₀ ▸ p, G, k, k0, k1, fun t ht => by rw [e t ht, e t₀ h₀]; exact hk t ht⟩
theorem Between.mono (h : Between f H ε) (hH : H ≤ H') (hε : ε ≤ ε') : Between f H' ε' := fun t₀ h₀ => by
  obtain ⟨p, G, k, k0, k1, hk⟩ := h t₀ h₀
  refine ⟨p, G, k, k0, k1.trans hH, fun t ht => ?_⟩
  have := mul_le_mul_of_nonneg_right hε (sq_nonneg (t - t₀))
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) p) (hk t ht).1,
    (hk t ht).2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) p)⟩
theorem Between.mul (h : Between f H ε) (h' : Between f' H' ε') : Between (fun t => f t * f' t) (H + H') (ε + ε') :=
  fun t₀ h₀ => by
  obtain ⟨p, G, k, k0, k1, hk⟩ := h t₀ h₀
  obtain ⟨p', G', k', k0', k1', hk'⟩ := h' t₀ h₀
  refine ⟨mul_nonneg p p', G + G', k + k', add_nonneg k0 k0', add_le_add k1 k1', fun t ht => ⟨?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul (hk t ht).1 (hk' t ht).1 (by positivity) (h t ht).1)
    rw [mul_mul_mul_comm, ← exp_add]; congr 2; ring
  · refine (mul_le_mul (hk t ht).2 (hk' t ht).2 (h' t ht).1 (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← exp_add]; congr 2; ring
theorem between_up (hA : 0 ≤ A) : Between (fun t => A * exp (-(b * t))) 0 0 := fun t₀ _ => by
  refine ⟨by positivity, -b, 0, le_rfl, le_rfl, fun t _ => ?_⟩
  have e : exp (-(b * t)) = exp (-(b * t₀)) * exp (-b * (t - t₀) - 0 * (t - t₀) ^ 2) := by rw [← exp_add]; congr 1; ring
  simp only [add_zero, sub_zero, e, mul_assoc, le_refl, and_self]
theorem between_down (hA : 0 ≤ A) (hb : |b| ≤ β) (hβ : 104 * β ≤ 2e-8) (top : ∀ t, |t| ≤ 52 → A * exp (-(b * t)) ≤ 0.67) :
    Between (fun t => 1 - A * exp (-(b * t))) (3.11 * β ^ 2) (4e-7 * β ^ 2) := fun t₀ h₀ => by
  obtain ⟨P, hP⟩ : ∃ P, P = A * exp (-(b * t₀)) := ⟨_, rfl⟩
  have p0 : 0 ≤ P := by rw [hP]; positivity
  have p1 : P ≤ 0.67 := hP ▸ top t₀ h₀
  have q0 : 0 < 1 - P := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = P / (1 - P) := ⟨_, rfl⟩
  have k0 : 0 ≤ κ := by rw [hκ]; positivity
  have k1 : κ ≤ 2.04 := by rw [hκ, div_le_iff₀ q0]; linarith
  have b2 : b ^ 2 ≤ β ^ 2 := sq_abs b ▸ pow_le_pow_left₀ (abs_nonneg b) hb 2
  simp only [← hP]
  refine ⟨q0.le, κ * b, (κ + κ ^ 2) / 2 * b ^ 2, by positivity,
    mul_le_mul (by nlinarith) b2 (sq_nonneg b) (by norm_num), fun t ht => ?_⟩
  have d : |t - t₀| ≤ 104 := (abs_sub ..).trans (by linarith)
  obtain ⟨pos, near⟩ := log_near k0 k1 (s := b * (t - t₀))
    (by rw [abs_mul]; exact (mul_le_mul hb d (abs_nonneg _) ((abs_nonneg b).trans hb)).trans (by linarith))
  have e : 1 - A * exp (-(b * t)) = (1 - P) * exp (log (1 + κ * (1 - exp (-(b * (t - t₀)))))) := by
    rw [exp_log pos, show -(b * t) = -(b * t₀) + -(b * (t - t₀)) by ring, exp_add, ← mul_assoc, ← hP, hκ]; field_simp; ring
  have m := mul_le_mul_of_nonneg_right b2 (sq_nonneg (t - t₀))
  rw [e, abs_le, mul_pow] at *
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [near.1])) q0.le,
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [near.2])) q0.le⟩
theorem Between.weighted (h : Between f H ε) {t₀ : ℝ} (h₀ : |t₀| ≤ 52) : ∃ G m, 1 / 8 ≤ m ∧ m ≤ 1 / 8 + H ∧ ∀ t, |t| ≤ 52 →
    rho 2 t₀ * f t₀ * exp (G * (t - t₀) - (m + ε) * (t - t₀) ^ 2) ≤ rho 2 t * f t ∧
    rho 2 t * f t ≤ rho 2 t₀ * f t₀ * exp (G * (t - t₀) - (m - ε) * (t - t₀) ^ 2) := by
  obtain ⟨-, G, k, k0, k1, hk⟩ := h t₀ h₀
  refine ⟨-(t₀ / 4) + G, 1 / 8 + k, by linarith, by linarith, fun t ht => ⟨?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk t ht).1 (rho_pos ..).le)
    rw [rho_move t t₀, mul_mul_mul_comm, ← exp_add]; congr 2; ring
  · refine (mul_le_mul_of_nonneg_left (hk t ht).2 (rho_pos ..).le).trans_eq ?_
    rw [rho_move t t₀, mul_mul_mul_comm, ← exp_add]; congr 2; ring
/-- The highest point of the weight on the grid within 37: its slope is small, or it lies at an end and rises toward it. -/
theorem Between.peak (h : Between f H ε) {n : ℕ} (hn : 0 < n) : ∃ t₀ G m : ℝ, |t₀| ≤ 37 ∧ 1 / 8 ≤ m ∧ m ≤ 1 / 8 + H ∧
    (∀ t, |t| ≤ 52 → rho 2 t₀ * f t₀ * exp (G * (t - t₀) - (m + ε) * (t - t₀) ^ 2) ≤ rho 2 t * f t ∧
      rho 2 t * f t ≤ rho 2 t₀ * f t₀ * exp (G * (t - t₀) - (m - ε) * (t - t₀) ^ 2)) ∧
    (rho 2 t₀ * f t₀ = 0 ∨ |G| ≤ (m + |ε|) / n ∨ t₀ = 37 ∧ 0 ≤ G ∨ t₀ = -37 ∧ G ≤ 0) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have inside {z : ℤ} (lo : -(37 * (n : ℤ)) ≤ z) (hi : z ≤ 37 * n) : |(z : ℝ) / n| ≤ 37 := by
    rw [abs_div, abs_of_pos n0, div_le_iff₀ n0, abs_le]
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  obtain ⟨z₀, hz, best⟩ := (Finset.Icc (-(37 * (n : ℤ))) (37 * n)).exists_max_image (fun z => rho 2 (z / n) * f (z / n))
    ⟨0, by simp⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.1 hz
  have h₀ := inside lo hi
  obtain ⟨G, m, m0, m1, hm⟩ := h.weighted (h₀.trans (by norm_num))
  refine ⟨_, G, m, h₀, m0, m1, hm, ?_⟩
  have p : 0 ≤ rho 2 (z₀ / n) * f (z₀ / n) := mul_nonneg (rho_pos ..).le (h _ (h₀.trans (by norm_num))).1
  have μ : 0 ≤ (m + |ε|) / n := by positivity
  rcases p.eq_or_lt with zero | pos
  · exact .inl zero.symm
  have step (d : ℤ) (d2 : (d : ℝ) ^ 2 = 1) (lo : -(37 * (n : ℤ)) ≤ z₀ + d) (hi : z₀ + d ≤ 37 * n) : G * d ≤ (m + |ε|) / n := by
    have := (hm _ ((inside lo hi).trans (by norm_num))).1.trans (best _ (Finset.mem_Icc.2 ⟨lo, hi⟩))
    rw [mul_le_iff_le_one_right pos, exp_le_one_iff, show (((z₀ + d : ℤ) : ℝ) / n - z₀ / n) = d / n by push_cast; ring,
      div_pow, d2, show G * (d / n) - (m + ε) * (1 / n ^ 2) = (G * d - (m + ε) / n) / n by field_simp,
      div_le_iff₀ n0] at this
    have := div_le_div_of_nonneg_right (add_le_add_right (le_abs_self ε) m) n0.le
    linarith
  by_cases up : G ≤ (m + |ε|) / n
  · by_cases down : -((m + |ε|) / n) ≤ G
    · exact .inr (.inl (abs_le.2 ⟨down, up⟩))
    · have e : z₀ = -(37 * n) := by
        by_contra ne
        have := step (-1) (by norm_num) (by omega) (by omega)
        push_cast at this; exact down (by linarith)
      exact .inr (.inr (.inr ⟨by rw [e]; push_cast; field_simp, by linarith [not_le.1 down]⟩))
  · have e : z₀ = 37 * n := by
      by_contra ne
      have := step 1 (by norm_num) (by omega) (by omega)
      push_cast at this; exact up (by linarith)
    exact .inr (.inr (.inl ⟨by rw [e]; push_cast; field_simp, by linarith [not_le.1 up]⟩))

/-! ## All entries -/
def Box (y : Fin 128 → ℝ) : Prop := ∀ k, |y k| ≤ 52
theorem Box.update {y} (h : Box y) (k) {t : ℝ} (ht : |t| ≤ 52) : Box (_root_.Function.update y k t) := fun i => by
  by_cases e : i = k
  · rw [e, update_self]; exact ht
  · rw [update_of_ne e]; exact h i
def Curved (H ε : ℝ) (w : (Fin 128 → ℝ) → ℝ≥0∞) : Prop := ∃ f : (Fin 128 → ℝ) → ℝ, ∀ y, Box y →
  w y = .ofReal (f y) ∧ ∀ k, Between (fun t => f (update y k t)) H ε
theorem top_le {c : Challenge} (hc : GoodChallenge c) {g : ℝ} (hg : g ≤ 2 / 3) {y} (hy : Box y) :
    max g 0 * exp (-Rejection.slope * ∑ k, autocorrelation c k * y k) ≤ 0.67 := by
  have sum : |∑ k, (autocorrelation c k : ℝ) * y k| ≤ 128 * (12 * 52) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 52) fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (weight_le hc k) (hy k) (abs_nonneg _) (by norm_num)
  have small : |-Rejection.slope * ∑ k, (autocorrelation c k : ℝ) * y k| ≤ 1 / 2 ^ 19 := by
    rw [abs_mul, abs_neg, abs_of_pos slope_pos]
    exact (mul_le_mul_of_nonneg_left sum slope_pos.le).trans (by norm_num [Rejection.slope])
  have near : exp (-Rejection.slope * ∑ k, autocorrelation c k * y k) ≤ 1 + 1 / 2 ^ 18 := by
    linarith [(abs_le.1 (abs_exp_sub_one_le (small.trans (by norm_num)))).2]
  exact (mul_le_mul (max_le hg (by norm_num)) near (exp_pos _).le (by norm_num)).trans (by norm_num)
theorem Curved.step {H ε w} (h : Curved H ε w) {E : Engine} (hg : ∀ l, E.g l ≤ 2 / 3) {c} (hc : GoodChallenge c) (l b) :
    Curved (H + 3.11 * (12 * Rejection.slope) ^ 2) (ε + 4e-7 * (12 * Rejection.slope) ^ 2) fun r => w r * shows E c l b r := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun y => f y * if b then max (E.g l) 0 * exp (-Rejection.slope * ∑ k, autocorrelation c k * y k) else
    1 - max (E.g l) 0 * exp (-Rejection.slope * ∑ k, autocorrelation c k * y k), fun y hy => ⟨?_, fun k => ((hf y hy).2 k).mul ?_⟩⟩
  · have f0 : 0 ≤ f y := by simpa using ((hf y hy).2 0 _ (hy 0)).1
    rw [ENNReal.ofReal_mul f0, ← (hf y hy).1, ← coin_eq (exp_pos _) ((top_le hc (hg l) hy).trans (by norm_num))]; rfl
  · have e (t) : max (E.g l) 0 * exp (-Rejection.slope * ∑ i, autocorrelation c i * update y k t i) =
        max (E.g l) 0 * exp (-Rejection.slope * ∑ i, autocorrelation c i * update y k 0 i) * exp (-(Rejection.slope * autocorrelation c k * t)) := by
      rw [sum_update, mul_assoc, ← exp_add]; congr 2; ring
    have A : 0 ≤ max (E.g l) 0 * exp (-Rejection.slope * ∑ i, autocorrelation c i * update y k 0 i) := by positivity
    cases b
    · refine (between_down A ?_ (by norm_num [Rejection.slope]) fun t ht => (e t).ge.trans (top_le hc (hg l) (hy.update k ht))).congr
        fun t _ => congrArg (1 - ·) (e t)
      rw [abs_mul, abs_of_pos slope_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (weight_le hc k) slope_pos.le
    · exact ((between_up A).mono (by positivity) (by positivity)).congr fun t _ => e t
end Graupel.Adaptive.Keygen.Back.Round
