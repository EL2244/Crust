import Ml87.Pingo.Rate.Proof.Program
import Ml87.Pingo.Rate.Proof.Base.Rate.Rest
import Ml87.Pingo.Rate.Proof.Base.Rate.Pairs
import Ml87.Glaze.Common.Tools.SpectrumEnergy
/-! # One rest: from a certificate to the chance that the ideal check fails -/
noncomputable section
namespace Ml87.Pingo.Rate
open Finset Real _root_.Pingo Common Coin
open Squares (varpi_pos)
open _root_.Pingo.Rate
open scoped ENNReal
open Common.Spectrum hiding wave energy_nonneg

/-- `ω²`. -/
def reserveQ (r : Row × ℕ) : ℚ := max (max (960 ^ 2 / variance r true) (32 * 941 ^ 2 / variance r false)) (1 / 99)
theorem reserve_eq (r : Row × ℕ) : reserve r = reserveQ r := by simp [reserve, reserveQ]

/-- Its check, for coefficients of the variances `v₁` and `v₂`. -/
def certified (c : Cert) (r : Row × ℕ) (v₁ v₂ : ℚ) : Bool :=
  decide (0 < c.k ∧ 0 ≤ c.μ ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧ reserveQ r ≤ 1 / 2 ∧ c.q * 6051200 ^ 2 ≤ c.k * (r.1.Bt - 1262) ^ 2 * (1 - reserveQ r)) &&
  forceQ (c.k * (2⁻¹ ^ 20 * (1 - reserveQ r))) fun f => forceQ (c.k * (256 * v₁ / variance r false)) fun a =>
  forceQ (c.k * (256 * v₂ / variance r true)) fun b => Plan.check ⟨60, 549 / 10, c.q, f, a, b, c.μ⟩ c.first c.later c.last c.ε

/-- The ideal values for `y` pass at the level `B̃ - 1262`. -/
def Ideal (r : Row × ℕ) (y : Fin 15 → Fin 256 → ℝ) : Prop :=
  gain r * stat 60 54.9 (fun k => max (spectrum r y k) (2⁻¹ ^ 20 * (1 - reserve r))) ≤ (r.1.Bt - 1262) ^ 2

theorem energy_eq {r : Row × ℕ} (hw : Wide r) (y : Place → ℝ) : energy (fun p : Fin 15 => if p.val < 7 then √(variance r false : ℝ) else
    √(variance r true)) y = spectrum r fun p k => y (p, k) := funext fun j => sum_congr rfl fun p _ => by
  rw [Glaze.Proof.value_eq]; beta_reduce
  by_cases hp : p.val < 7
  · rw [if_pos hp, decide_eq_false (not_le.2 hp), sq_sqrt (var_pos hw _).le]; rfl
  · rw [if_neg hp, decide_eq_true (not_lt.1 hp), sq_sqrt (var_pos hw _).le]; rfl

variable {X : Type} [Countable X] {P : PMF X} {φ : X → Place → ℝ} {r : Row × ℕ} {C : ℝ≥0∞}
theorem mgf_of_tilt (hw : Wide r) {k μ v₁ v₂ : ℝ} (k0 : 0 < k) (μ0 : 0 ≤ μ) (a0 : 0 ≤ v₁) (b0 : 0 ≤ v₂)
    (h : Tilt P φ (byPart v₁ v₂) (fun i => 128 * (μ * k) / byPart (variance r false : ℝ) (variance r true) i) C) :
    Mgf P (fun x j => k * spectrum r (fun p k => φ x (p, k)) j) (k * (256 * v₁ / variance r false)) (k * (256 * v₂ / variance r true)) μ C := by
  have V1 := var_pos hw false
  have V2 := var_pos hw true
  have m := scale_mgf k0 (Tilt.mgf (σ₁ := √(variance r false)) (σ₂ := √(variance r true)) (v₁ := v₁) (v₂ := v₂) (μ₀ := μ * k)
    (sqrt_pos.2 V1).ne' (sqrt_pos.2 V2).ne' a0 b0 (by positivity) (by
      refine (congrArg (fun m => Tilt P φ (byPart v₁ v₂) m C) (funext fun i => ?_)).mp h
      unfold byPart; split_ifs
      · rw [sq_sqrt V1.le]
      · rw [sq_sqrt V2.le]))
  simpa only [energy_eq hw, sq_sqrt V1.le, sq_sqrt V2.le] using m

theorem level_lt (hw : Wide r) {k q : ℚ} (k0 : 0 < k) (lev : q * 6051200 ^ 2 ≤ k * (r.1.Bt - 1262) ^ 2 * (1 - reserveQ r))
    {y : Fin 15 → Fin 256 → ℝ} (bad : ¬Ideal r y) : (q : ℝ) < stat (60 : ℚ) (549 / 10 : ℚ) fun j =>
      max (k * spectrum r y j) (k * (2⁻¹ ^ 20 * (1 - reserveQ r)) : ℚ) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast k0
  have lev : (q : ℝ) * 6051200 ^ 2 ≤ k * (r.1.Bt - 1262) ^ 2 * (1 - reserve r) := by rw [reserve_eq]; exact_mod_cast lev
  have ω0 := sub_pos.2 (reserve_mem hw).2
  have ϖ := pow_le_pow_left₀ varpi_pos.le varpi_mem.2 2
  push_cast
  simp only [← reserve_eq, ← mul_max_of_nonneg _ _ k0.le]
  rw [_root_.Pingo.Rate.stat_mul _ _ k0.le, show (549 / 10 : ℝ) = 54.9 by norm_num]
  rw [Ideal, not_le, gain, div_mul_eq_mul_div, lt_div_iff₀ ω0] at bad
  generalize stat 60 54.9 _ = S at *
  have S0 : 0 ≤ S := by
    by_contra n
    nlinarith [mul_nonneg (sq_nonneg ((r.1.Bt : ℝ) - 1262)) ω0.le, mul_nonneg (sq_nonneg varpi) (neg_nonneg.2 (not_le.1 n).le)]
  have := mul_lt_mul_of_pos_left (bad.trans_le (mul_le_mul_of_nonneg_right ϖ S0)) k0
  nlinarith

theorem ideal_fails (hw : Wide r) {c : Cert} {v₁ v₂ : ℚ} (hc : certified c r v₁ v₂ = true) (h : Tilt P φ (byPart (v₁ : ℝ) v₂)
      (fun i => 128 * (c.μ * c.k) / byPart (variance r false : ℝ) (variance r true) i) C) :
    mean P (fun x => ind ¬Ideal r fun p k => φ x (p, k)) ≤ C * .ofReal c.ε := by
  simp only [certified, forceQ_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨k0, μ0, a0, b0, ω, lev⟩, plan⟩ := hc
  have m := mgf_of_tilt hw (by exact_mod_cast k0) (by exact_mod_cast μ0) (by exact_mod_cast a0) (by exact_mod_cast b0) h
  exact le_trans (mean_mono _ fun x _ => ind_mono (level_lt hw k0 lev))
    (Plan.tail (s := fun x j => c.k * spectrum r (fun p k => φ x (p, k)) j) (by convert m using 1 <;> simp)
      (fun x _ j => mul_nonneg (by exact_mod_cast k0.le) (spectrum_nonneg hw _ j)) plan)

/-- The program `Shape` passes, and so the part, if the ideal values pass for a vector within `η` of the rest. -/
theorem passes_of_ideal (row : r ∈ rows) (hω : reserveQ r ≤ 1 / 2) {D : ℤ} (hD : 0 < D) {x y : Fin 15 → Fin 256 → ℝ} {η : ℚ}
    (grid : ∀ j t, ∃ n : ℤ, D * x j t = n) (near : ∀ j t, |x j t - y j t| ≤ η)
    (small : 6051200 ^ 2 * (256 * η ^ 2 * (7 / variance r false + 8 / variance r true)) ≤ 1.22 ^ 2 * (1 - reserveQ r))
    (h : Ideal r y) (share : Vec 7 Fq) : JointTest.Passes (checked r.1 r.2 ⟨share, x, shaped r (fun j t => _root_.round (D * x j t)) D⟩) 60 54.9 := by
  have hw := (rows_wide _ row).1
  have hr := dev_le row
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have e : (fun j t => ((_root_.round (D * x j t) : ℤ) : ℝ) / D) = x := funext₂ fun j t => by
    obtain ⟨n, hn⟩ := grid j t
    rw [hn, round_intCast, ← hn, mul_div_cancel_left₀ _ D0.ne']
  have ω0 := sub_pos.2 (reserve_mem hw).2
  have := (passes_of_spread (D := D) share hr hw (by exact_mod_cast hD) (spread_of_ideal (x := fun j t => _root_.round (D * x j t)) (z := x - y) hw
    (by rw [reserve_eq]; simpa using (Rat.cast_le (K := ℝ)).2 hω) hr (by exact_mod_cast hD) (by rw [e, add_sub_cancel]) ?_ (rows_wide _ row).2.1 h)).2
  · rwa [e] at this
  have small : (6051200 : ℝ) ^ 2 * (256 * η ^ 2 * (7 / variance r false + 8 / variance r true)) ≤ 1.22 ^ 2 * (1 - reserve r) := by
    rw [reserve_eq]; have := (Rat.cast_le (K := ℝ)).2 small; push_cast at this; convert this using 2
  have V1 := var_pos hw false
  have V2 := var_pos hw true
  have s : ∑ j : Fin 15, (∑ t, (x - y) j t ^ 2) / variance r (decide (7 ≤ j.val)) ≤
      256 * η ^ 2 * (7 / variance r false + 8 / variance r true) := by
    refine (sum_le_sum (g := fun j : Fin 15 => 256 * (η : ℝ) ^ 2 / variance r (decide (7 ≤ j.val))) fun j _ =>
      div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ ((η : ℝ) ^ 2) fun t _ =>
        sq_le_sq' (abs_le.1 (near j t)).1 (abs_le.1 (near j t)).2).trans_eq (by simp)) (var_pos hw _).le).trans_eq ?_
    simp [Fin.sum_univ_succ]; ring
  have ϖ := pow_le_pow_left₀ varpi_pos.le varpi_mem.2 2
  rw [sum_spectrum, gain, div_mul_eq_mul_div, div_le_iff₀ ω0]
  have := mul_le_mul ϖ s (sum_nonneg fun j _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (var_pos hw _).le) (by positivity)
  linarith
end Ml87.Pingo.Rate
