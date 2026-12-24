import Graupel.Proof.HeadSpec
import Graupel.Proof.HeadThetaMix
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Complex Real
namespace Theta

theorem tt_eq : (P4 : ℝ) = 349707832321 := by norm_num [P4, P]

theorem th_nonneg (k : ℕ) : 0 ≤ angleOf k := by rw [angleOf]; positivity

theorem th_le {k : ℕ} (hk : k ≤ 1770) : angleOf k ≤ 318017 / 10 ^ 13 := by
  have h : (k : ℝ) ≤ 1770 := by exact_mod_cast hk
  rw [angleOf, tt_eq, div_le_iff₀ (by norm_num)]
  nlinarith [pi_lt_d4, pi_pos, Nat.cast_nonneg (α := ℝ) k]

theorem join {s₁ s₂ q m₁ m₂ P₁ P₂ B : ℂ} {a b : ℝ} (n₁ : ‖s₁‖ ≤ 1) (n₂ : ‖s₂‖ ≤ 1)
    (c₁ : ‖s₁ - q * m₁‖ ≤ 1 / 10 ^ 19) (c₂ : ‖s₂ - q * m₂‖ ≤ 1 / 10 ^ 19)
    (b₁ : ‖m₁ - P₁‖ ≤ 33 / 10 ^ 20 + 10301 / 10000 * (2061 / 1000) * a)
    (b₂ : ‖m₂ - P₂‖ ≤ 33 / 10 ^ 20 + 15103 / 10000 * (2061 / 1000) * b)
    (p₁ : ‖P₁‖ ≤ 100001 / 100000) (p₂ : ‖P₂‖ ≤ 100001 / 100000) (p : ‖P₁ * P₂ - B‖ ≤ 1 / 10 ^ 25)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 99 / 10000) :
    ‖s₁ * s₂ - q ^ 2 * B‖ ≤ 3 / 10 ^ 19 + ‖q ^ 2‖ * (1 / 10 ^ 18 + (32 / 10 * b + 22 / 10 * a)) := by
  have e : s₁ * s₂ - q ^ 2 * B = ((s₁ - q * m₁) * s₂ + (s₁ - (s₁ - q * m₁)) * (s₂ - q * m₂)) +
      q ^ 2 * ((m₁ - P₁) * (P₂ + (m₂ - P₂)) + P₁ * (m₂ - P₂) + (P₁ * P₂ - B)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · have u : ‖s₁ - (s₁ - q * m₁)‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [norm_mul, norm_mul]
    have := mul_le_mul c₁ n₂ (norm_nonneg _) (by norm_num)
    have := mul_le_mul u c₂ (norm_nonneg _) (by norm_num)
    linarith
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) (norm_nonneg _)
    have u : ‖P₂ + (m₂ - P₂)‖ ≤ 1031 / 1000 := (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, norm_mul]
    have := mul_le_mul b₁ u (norm_nonneg _) (by positivity)
    have := mul_le_mul p₁ b₂ (norm_nonneg _) (by norm_num)
    linarith

end Theta
open Graupel.Proof.Head.Theta in
theorem coin_of : Close → Coin := by
  rintro ⟨c₁, c₂⟩ k hk
  obtain ⟨d₁, d₂, d₃⟩ := coinData
  obtain ⟨q, hq, hq'⟩ := root_zed (angleOf k * natScale)
  have hw : (angleOf k * natScale) ^ 2 ≤ 2007 ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg (th_nonneg k) nat_pos.le) ?_ 2
    refine (mul_le_mul_of_nonneg_right (th_le hk) nat_pos.le).trans ?_
    rw [nat_eq]; norm_num
  have hπ : 98696 / 10000 ≤ π ^ 2 := by nlinarith [pi_gt_d6]
  have y₁ : 47 / 10 ≤ 34400000 / (11 / 10 + (angleOf k * natScale) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have y₂ : 47 / 10 ≤ 19000000 / (11 / 10 + (angleOf k * natScale) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨m₁, s₁, b₁⟩ := mix_sum d₁ (A := 17365) (by norm_num) y₁ (by rw [nat_eq]; push_cast; linarith) hq hq'
  obtain ⟨m₂, s₂, b₂⟩ := mix_sum d₂ (A := 31483) (by norm_num) y₂ (by rw [nat_eq]; push_cast; linarith) hq hq'
  have hz : ‖(1 - I * (angleOf k * natScale : ℝ))⁻¹‖ ≤ ((1 : ℚ) : ℝ) := by simpa using norm_zed_le (angleOf k * natScale)
  rw [show (1 - I * (angleOf k * natScale : ℝ))⁻¹ = zed k from rfl] at b₁ b₂ hq hz
  have p₁ := ev_le_of hz d₁.2.2.2
  have p₂ := ev_le_of hz d₂.2.2.2
  have p := ev_le_of hz d₃
  rw [ev_sub, ev_mul, ev_data] at p
  push_cast at b₁ b₂ p₁ p₂ p
  have := join (norm_square 223 17365 (angleOf k)) (norm_square 123 31483 (angleOf k)) (square_close c₁ s₁) (square_close c₂ s₂)
    b₁ b₂ p₁ p₂ p (Real.exp_pos _).le (Real.exp_pos _).le (exp_small y₂)
  rwa [hq] at this
end Graupel.Proof.Head
