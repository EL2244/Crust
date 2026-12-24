import Graupel.Proof.NoiseSplitWide
import Graupel.Proof.RangeNum
open Graupel.Reshare
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name

def part (n : Name) (e : ℕ) : ℚ := 1 + (if n.sub then 9025 / 10 else 6438 / 10) +
  17528 / 100 * e * (((n.moduli 6).filter (· ≠ 1)).sum : ℕ) / ((specials n.shape.2.2.1).prod : ℕ)
def bound : Name → ℕ | .dealt _ => 42200 | .made _ => 84400
def share (n : Name) : ℚ := part n (bound n)
theorem gain_eq (n : Name) : gain n = rho * share n := by
  have e : n.err = bound n := by cases n <;> simp [Name.err, bound]
  rw [gain, ← rho, e, share, part]
  generalize ((n.moduli 6).filter (· ≠ 1)).sum = a, (specials n.shape.2.2.1).prod = b
  cases n.sub <;> norm_num [one, smax, s2max]
def sweepPart (f : ℚ) : ℚ := 192 * (share (gol 1) + share (gol 2) + share (gol 3) + share (gol 4)) + 96 * share (gol 5) +
  32 * (share z2 + share z4) + 16 * f + 8 * share (rs 6) + 4 * share (rs 5) + 2 * share (rs 4) + share (rs 3)
def strandPart (f : ℚ) : ℚ := 2 * (960 * share (rs 8) + sweepPart f) + share ks1
def headsPart (f : ℚ) : ℚ := 2 * (960 * (16 * share (rs 7) + 4 * share (rs 0) + share (rs 1)) + sweepPart f + share ks1)
theorem strand_eq : strandGain = √50 * (rho * strandPart (share frob)) := by
  simp only [strandGain, sweepGain, gain_eq, strandPart, sweepPart]; push_cast; ring
theorem heads_eq : headsGain = rho * headsPart (share frob) := by
  simp only [headsGain, sweepGain, gain_eq, headsPart, sweepPart]; push_cast; ring
theorem parts : 0 ≤ strandPart (share frob) ∧ strandPart (share frob) ≤ 2704900 ∧ 0 ≤ headsPart (share frob) ∧
    headsPart (share frob) ≤ 27466200 := by decide +kernel
theorem rho_mem : 38908.6 ≤ rho ∧ rho ≤ 38908.7 := by
  have a : 77817.2 ≤ √(256 * 385 * 61440) := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √(256 * 385 * 61440) ≤ 77817.3 := Real.sqrt_le_iff.2 (by norm_num)
  unfold rho; constructor <;> linarith
theorem root_mem : 7.07106 ≤ √50 ∧ √50 ≤ 7.07107 := ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 (by norm_num)⟩
theorem Q6_eq : (Q : ℝ) = 164050502856966476885512268697044973636617432048641 := by
  exact_mod_cast (by decide +kernel : Q = 164050502856966476885512268697044973636617432048641)
theorem strand_nonneg : 0 ≤ strandGain := by
  rw [strand_eq]; exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg rho_pos.le (Rat.cast_nonneg.2 parts.1))
theorem heads_nonneg : 0 ≤ headsGain := by rw [heads_eq]; exact mul_nonneg rho_pos.le (Rat.cast_nonneg.2 parts.2.2.1)
theorem le_of_pow {x e : ℝ} {a : ℕ} (h : (2 : ℝ) ^ e < a) (hx : x * a ≤ Q) (x0 : 0 ≤ x) : x ≤ 2 ^ (-e) * Q := by
  rw [Real.rpow_neg zero_le_two, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h.le x0).trans hx
theorem upper : strandGain ≤ 7.07107 * (38908.7 * 2704900) ∧ headsGain ≤ 38908.7 * 27466200 := by
  obtain ⟨s0, s1, h0, h1⟩ := parts
  rw [strand_eq, heads_eq]
  exact ⟨mul_le_mul root_mem.2 (mul_le_mul rho_mem.2 (by exact_mod_cast s1) (by exact_mod_cast s0) (by norm_num))
      (mul_nonneg rho_pos.le (by exact_mod_cast s0)) (by norm_num),
    mul_le_mul rho_mem.2 (by exact_mod_cast h1) (by exact_mod_cast h0) (by norm_num)⟩
theorem figures_held : Figures := by
  obtain ⟨s, h⟩ := upper
  have := strand_nonneg; have := heads_nonneg
  exact ⟨le_of_pow (Range.rpow_lt_nat (383802 * 2 ^ 100) 11855 100 (by norm_num) (by norm_num) (by decide +kernel))
      (by rw [Q6_eq]; push_cast; linarith) (by positivity),
    le_of_pow (Range.rpow_lt_nat (15700000 * 2 ^ 100) 1239 10 (by norm_num) (by norm_num) (by decide +kernel))
      (by rw [Q6_eq]; push_cast; linarith) (by positivity)⟩
end Graupel.Proof.Noise.Walk
