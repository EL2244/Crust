import Pingo.Rate.Proof.Program
import Pingo.Rate.Proof.Pairs

/-! # One rest: from the tilt bound on its coefficients and a certificate to the chance that the ideal check fails -/
noncomputable section
namespace Pingo.Rate
open Finset Real Common Common.Spectrum Coin Squares
open scoped ENNReal

theorem scale_mgf {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {a b μ k : ℝ} {C : ℝ≥0∞} (hk : 0 < k) (h : Mgf P s a b (μ * k) C) :
    Mgf P (fun x j => k * s x j) (k * a) (k * b) μ C := fun l hl => by
  have := h (fun j => l j * k) fun j => ⟨by nlinarith [(hl j).1], by linarith [(hl j).2.1], by linarith [(hl j).2.2]⟩
  simpa only [gen, mul_assoc] using this

theorem stat_mul (τ A : ℝ) {c : ℝ} (hc : 0 ≤ c) (v : Fin 128 → ℝ) : stat τ A (fun j => c * v j) = c * stat τ A v := by
  simp only [stat, ← mul_sum, mul_div_assoc, ← mul_sub, mul_pow]
  rw [sqrt_mul (sq_nonneg _), sqrt_sq hc]; ring

/-- `ω²`. -/
def reserveQ (r : Row) : ℚ := max (1200 ^ 2 / variance r true) (32 * 1183 ^ 2 / variance r false)
theorem reserve_eq (r : Row) : reserve r = reserveQ r := by simp [reserve, reserveQ]

/-- A certificate for one rest: the tilt, the level and the shells, for energies at the scale `k`. -/
structure Cert where (k μ q : ℚ) (first : Shell) (later : List Shell) (last : ℚ × ℚ) (ε : ℚ)
/-- Its check, for coefficients of the variances `v₁` and `v₂`. -/
def Cert.check (c : Cert) (r : Row) (v₁ v₂ : ℚ) : Bool :=
  decide (0 < c.k ∧ 0 ≤ c.μ ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧ reserveQ r ≤ 1 / 2 ∧ c.q * 6051200 ^ 2 ≤ c.k * (r.Bt - 1170) ^ 2 * (1 - reserveQ r)) &&
  forceQ (c.k * (2⁻¹ ^ 20 * (1 - reserveQ r))) fun f => forceQ (c.k * (256 * v₁ / variance r false)) fun a =>
  forceQ (c.k * (256 * v₂ / variance r true)) fun b => Plan.check ⟨49, 4476 / 100, c.q, f, a, b, c.μ⟩ c.first c.later c.last c.ε

/-- The ideal values for `y` pass at the level `B̃ - 1170`. -/
def Ideal (r : Row) (y : Fin 11 → Fin 256 → ℝ) : Prop :=
  gain r * stat 49 44.76 (fun k => max (spectrum r y k) (2⁻¹ ^ 20 * (1 - reserve r))) ≤ (r.Bt - 1170) ^ 2

theorem energy_eq {r : Row} (hw : Wide r) (y : Place → ℝ) : energy (fun p : Fin 11 => if p.val < 5 then √(variance r false : ℝ) else
    √(variance r true)) y = spectrum r fun p k => y (p, k) := funext fun j => sum_congr rfl fun p _ => by
  rw [Glaze.Proof.value_eq]; beta_reduce
  by_cases hp : p.val < 5
  · rw [if_pos hp, decide_eq_false (not_le.2 hp), sq_sqrt (var_pos hw _).le]; rfl
  · rw [if_neg hp, decide_eq_true (not_lt.1 hp), sq_sqrt (var_pos hw _).le]; rfl

variable {X : Type} [Countable X] {P : PMF X} {φ : X → Place → ℝ} {r : Row} {C : ℝ≥0∞}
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

theorem level_lt (hw : Wide r) {k q : ℚ} (k0 : 0 < k) (lev : q * 6051200 ^ 2 ≤ k * (r.Bt - 1170) ^ 2 * (1 - reserveQ r))
    {y : Fin 11 → Fin 256 → ℝ} (bad : ¬Ideal r y) : (q : ℝ) < stat (49 : ℚ) (4476 / 100 : ℚ) fun j =>
      max (k * spectrum r y j) (k * (2⁻¹ ^ 20 * (1 - reserveQ r)) : ℚ) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast k0
  have lev : (q : ℝ) * 6051200 ^ 2 ≤ k * (r.Bt - 1170) ^ 2 * (1 - reserve r) := by rw [reserve_eq]; exact_mod_cast lev
  have ω0 := sub_pos.2 (reserve_mem hw).2
  have ϖ := pow_le_pow_left₀ varpi_pos.le varpi_mem.2 2
  push_cast
  simp only [← reserve_eq, ← mul_max_of_nonneg _ _ k0.le]
  rw [stat_mul _ _ k0.le, show (4476 / 100 : ℝ) = 44.76 by norm_num]
  rw [Ideal, not_le, gain, div_mul_eq_mul_div, lt_div_iff₀ ω0] at bad
  generalize stat 49 44.76 _ = S at *
  have S0 : 0 ≤ S := by
    by_contra n
    nlinarith [mul_nonneg (sq_nonneg ((r.Bt : ℝ) - 1170)) ω0.le, mul_nonneg (sq_nonneg varpi) (neg_nonneg.2 (not_le.1 n).le)]
  have := mul_lt_mul_of_pos_left (bad.trans_le (mul_le_mul_of_nonneg_right ϖ S0)) k0
  nlinarith

theorem ideal_fails (hw : Wide r) {c : Cert} {v₁ v₂ : ℚ} (hc : c.check r v₁ v₂ = true) (h : Tilt P φ (byPart (v₁ : ℝ) v₂)
      (fun i => 128 * (c.μ * c.k) / byPart (variance r false : ℝ) (variance r true) i) C) :
    mean P (fun x => ind ¬Ideal r fun p k => φ x (p, k)) ≤ C * .ofReal c.ε := by
  simp only [Cert.check, forceQ_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨k0, μ0, a0, b0, ω, lev⟩, plan⟩ := hc
  have m := mgf_of_tilt hw (by exact_mod_cast k0) (by exact_mod_cast μ0) (by exact_mod_cast a0) (by exact_mod_cast b0) h
  exact le_trans (mean_mono _ fun x _ => ind_mono (level_lt hw k0 lev))
    (Plan.tail (s := fun x j => c.k * spectrum r (fun p k => φ x (p, k)) j) (by convert m using 1 <;> simp)
      (fun x _ j => mul_nonneg (by exact_mod_cast k0.le) (spectrum_nonneg hw _ j)) plan)

/-- The program `Shape` passes, and so the part, if the ideal values pass for a vector within `η` of the rest. -/
theorem passes_of_ideal (row : r ∈ rows) (hω : reserveQ r ≤ 1 / 2) {D : ℤ} (hD : 0 < D) {x y : Fin 11 → Fin 256 → ℝ} {η : ℚ}
    (grid : ∀ j t, ∃ n : ℤ, D * x j t = n) (near : ∀ j t, |x j t - y j t| ≤ η)
    (small : 6051200 ^ 2 * (256 * η ^ 2 * (5 / variance r false + 6 / variance r true)) ≤ 2.3 ^ 2 * (1 - reserveQ r))
    (h : Ideal r y) (share : Vec 5 Fq) : Part.Passes r ⟨share, x, shaped r (fun j t => round (D * x j t)) D⟩ := by
  have hw := (rowsWide_proof r row).1
  have size : ∀ r ∈ rows, 1170 ≤ r.Bt ∧ r.Bt ≤ 1028000 := by decide
  have hr : Relation.dev r ≤ 0.17 := by
    have : (r.Bt : ℝ) ≤ 1028000 := by exact_mod_cast (size r row).2
    rw [Relation.dev, div_le_iff₀ varpi_pos]; linarith [varpi_mem.1]
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have e : (fun j t => ((round (D * x j t) : ℤ) : ℝ) / D) = x := funext₂ fun j t => by
    obtain ⟨n, hn⟩ := grid j t
    rw [hn, round_intCast, ← hn, mul_div_cancel_left₀ _ D0.ne']
  have ω0 := sub_pos.2 (reserve_mem hw).2
  have := (passes_of_spread (D := D) share hr hw (by exact_mod_cast hD) (spread_of_ideal (x := fun j t => round (D * x j t)) (z := x - y) hw
    (by rw [reserve_eq]; simpa using (Rat.cast_le (K := ℝ)).2 hω) hr (by exact_mod_cast hD) (by rw [e, add_sub_cancel]) ?_ (size r row).1 h)).2
  · rwa [e] at this
  have small : (6051200 : ℝ) ^ 2 * (256 * η ^ 2 * (5 / variance r false + 6 / variance r true)) ≤ 2.3 ^ 2 * (1 - reserve r) := by
    rw [reserve_eq]; have := (Rat.cast_le (K := ℝ)).2 small; push_cast at this; convert this using 2
  have V1 := var_pos hw false
  have V2 := var_pos hw true
  have s : ∑ j : Fin 11, (∑ t, (x - y) j t ^ 2) / variance r (decide (5 ≤ j.val)) ≤
      256 * η ^ 2 * (5 / variance r false + 6 / variance r true) := by
    refine (sum_le_sum (g := fun j : Fin 11 => 256 * (η : ℝ) ^ 2 / variance r (decide (5 ≤ j.val))) fun j _ =>
      div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ ((η : ℝ) ^ 2) fun t _ =>
        sq_le_sq' (abs_le.1 (near j t)).1 (abs_le.1 (near j t)).2).trans_eq (by simp)) (var_pos hw _).le).trans_eq ?_
    simp [Fin.sum_univ_succ]; ring
  have ϖ := pow_le_pow_left₀ varpi_pos.le varpi_mem.2 2
  rw [sum_spectrum, gain, div_mul_eq_mul_div, div_le_iff₀ ω0]
  have := mul_le_mul ϖ s (sum_nonneg fun j _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (var_pos hw _).le) (by positivity)
  linarith
end Pingo.Rate
