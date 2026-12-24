import LowerBounds.Timelock.Proof.Far.Average
/-! The sharper slope: the constant and its bounds. -/
namespace LowerBounds.Timelock.Far
open Real Set
open scoped ENNReal

noncomputable def kstar (ε : ℝ) : ℝ := sInf ((fun ρ => (1 / ε + ρ) / (binEntropy ρ / log 2)) '' Ioo 0 1)

def BoundSlope (K : Type*) : Prop := ∀ (S : Sched K) (ε : ℝ) (T H r E : ℕ), 0 < ε → ε ≤ 1 → 1 ≤ E → S.Serves ε T →
  4 * len ε (H + E - 1) ≤ len ε T →
  ENNReal.ofReal (kstar ε * (logb 2 (len ε T / len ε (H + E - 1)) - logb 2 (logb 2 (len ε T / len ε (H + E - 1))) - 2.1))
    ≤ Filter.liminf (S.avgAt H r E) Filter.atTop

theorem h_pos {ρ : ℝ} (h : ρ ∈ Ioo (0 : ℝ) 1) : 0 < binEntropy ρ / log 2 := div_pos (binEntropy_pos h.1 h.2) ln2_pos

theorem kstar_bdd {ε : ℝ} (hε : 0 < ε) : BddBelow ((fun ρ => (1 / ε + ρ) / (binEntropy ρ / log 2)) '' Ioo 0 1) :=
  ⟨0, by rintro _ ⟨ρ, h, rfl⟩; exact div_nonneg (by have := h.1; positivity) (h_pos h).le⟩

theorem kstar_mul {ε ρ : ℝ} (hε : 0 < ε) (h : ρ ∈ Ioo (0 : ℝ) 1) : kstar ε * (binEntropy ρ / log 2) ≤ 1 / ε + ρ :=
  (le_div_iff₀ (h_pos h)).1 (csInf_le (kstar_bdd hε) ⟨ρ, h, rfl⟩)

theorem kstar_le {ε : ℝ} (hε : 0 < ε) : kstar ε ≤ 1 / ε + 1 / 2 := by
  have := kstar_mul (ρ := 2⁻¹) hε ⟨by norm_num, by norm_num⟩
  rw [binEntropy_two_inv, div_self ln2_pos.ne'] at this
  linarith

theorem le_kstar {ε κ : ℝ} (h : ∀ ρ ∈ Ioo (0 : ℝ) 1, κ * (binEntropy ρ / log 2) ≤ 1 / ε + ρ) : κ ≤ kstar ε :=
  le_csInf ⟨_, 2⁻¹, ⟨by norm_num, by norm_num⟩, rfl⟩ (by rintro _ ⟨ρ, hρ, rfl⟩; exact (le_div_iff₀ (h_pos hρ)).2 (h ρ hρ))

theorem inv_le_kstar {ε : ℝ} (hε : 0 < ε) : 1 / ε ≤ kstar ε := le_kstar fun ρ h => by
  have a : binEntropy ρ / log 2 ≤ 1 := (div_le_one ln2_pos).2 binEntropy_le_log_two
  have b : 0 < 1 / ε := by positivity
  nlinarith [h.1]

theorem pinsker_u {u : ℝ} (h : |u| < 1) : u ^ 2 ≤ (1 + u) * log (1 + u) + (1 - u) * log (1 - u) := by
  have h1 := abs_lt.1 h
  have h2 : |u ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg u)]; nlinarith
  have s := ((hasSum_log_sub_log_of_abs_lt_one h).mul_left u).sub (hasSum_pow_div_log_of_abs_lt_one h2)
  have e : log (1 - u ^ 2) = log (1 + u) + log (1 - u) := by
    rw [← log_mul (by linarith) (by linarith)]; congr 1; ring
  have t := le_hasSum s 0 fun k _ => by
    have p : 0 ≤ (u ^ 2) ^ (k + 1) := by positivity
    have q : u * (2 * (1 / (2 * (k : ℝ) + 1)) * u ^ (2 * k + 1)) - (u ^ 2) ^ (k + 1) / (k + 1) =
        (u ^ 2) ^ (k + 1) / ((2 * k + 1) * (k + 1)) := by field_simp; ring
    rw [q]; positivity
  rw [e] at t
  norm_num at t
  nlinarith

theorem binEntropy_le {ρ : ℝ} (h : ρ ∈ Ioo (0 : ℝ) 1) : binEntropy ρ ≤ log 2 - (2 * ρ - 1) ^ 2 / 2 := by
  have p := pinsker_u (u := 2 * ρ - 1) (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  rw [show 1 + (2 * ρ - 1) = 2 * ρ by ring, show 1 - (2 * ρ - 1) = 2 * (1 - ρ) by ring,
    log_mul (by norm_num) h.1.ne', log_mul (by norm_num) (by linarith [h.2])] at p
  simp only [binEntropy, log_inv]
  nlinarith

theorem kstar_ge {ε : ℝ} (hε : 0 < ε) : 1 / ε + 1 / 2 - log 2 / 8 * ε ≤ kstar ε := le_kstar fun ρ h => by
  have l := ln2_pos
  have h0 := (h_pos h).le
  set t := (2 * ρ - 1) ^ 2 / (2 * log 2) with ht
  have t0 : 0 ≤ t := by positivity
  have h1 : binEntropy ρ / log 2 ≤ 1 - t := by
    rw [div_le_iff₀ l, ht]
    have : (1 - (2 * ρ - 1) ^ 2 / (2 * log 2)) * log 2 = log 2 - (2 * ρ - 1) ^ 2 / 2 := by field_simp
    rw [this]; exact binEntropy_le h
  have a0 : 0 < 1 / ε + ρ := by have := h.1; positivity
  have k : 1 / ε + 1 / 2 - log 2 / 8 * ε ≤ (1 / ε + ρ) * (1 + t) := by
    have e : t / ε + (ρ - 1 / 2) + log 2 / 8 * ε = (2 * ρ - 1 + ε * log 2 / 2) ^ 2 / (2 * ε * log 2) := by
      rw [ht]; field_simp; ring
    have n : 0 ≤ (2 * ρ - 1 + ε * log 2 / 2) ^ 2 / (2 * ε * log 2) := by positivity
    have m : 0 ≤ ρ * t := mul_nonneg h.1.le t0
    have d : (1 / ε + ρ) * (1 + t) = 1 / ε + ρ + t / ε + ρ * t := by ring
    linarith
  calc _ ≤ (1 / ε + ρ) * (1 + t) * (binEntropy ρ / log 2) := mul_le_mul_of_nonneg_right k h0
    _ ≤ (1 / ε + ρ) * (1 + t) * (1 - t) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg a0.le (sq_nonneg t)]

theorem kstar_split {ε p q : ℝ} (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q) :
    ε * kstar ε * ((p + q) * log (p + q) - p * log p - q * log q) ≤ log 2 * (p + q + ε * p) := by
  have G : 0 < p + q := by positivity
  have l := ln2_pos
  have h := kstar_mul (ρ := p / (p + q)) hε ⟨by positivity, (div_lt_one G).2 (by linarith)⟩
  have e : binEntropy (p / (p + q)) = ((p + q) * log (p + q) - p * log p - q * log q) / (p + q) := by
    have : 1 - p / (p + q) = q / (p + q) := by field_simp; ring
    simp only [binEntropy, log_inv, this]
    rw [log_div hp.ne' G.ne', log_div hq.ne' G.ne']; field_simp; ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ ε * (p + q) * log 2 by positivity)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> field_simp

end LowerBounds.Timelock.Far
