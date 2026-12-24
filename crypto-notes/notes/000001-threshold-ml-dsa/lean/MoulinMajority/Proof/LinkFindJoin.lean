import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Findings.TailNum
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open Moulin
noncomputable section
namespace MoulinMajority.ByteBlame.Finding
open Classical Finset Shared.Games Moulin.Proof Common
open Common (Gains)
open scoped ENNReal
variable {G : Setup}

theorem number (n N : ℕ) (h : N ≤ 2 ^ 300) : (n : ℝ≥0∞) * .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8) + (n * (1 / 2 ^ 32) +
    n * (2 ^ 14 * N / 2 ^ 1536)) ≤ .ofReal (n / 2 ^ (22.88 : ℝ)) := by
  have a : (2 ^ 14 * N / 2 ^ 1536 : ℝ≥0∞) ≤ 1 / 2 ^ 32 := by
    have : (N : ℝ≥0∞) ≤ 2 ^ 300 := by exact_mod_cast h
    refine ENNReal.div_le_of_le_mul ((mul_le_mul_right this _).trans ?_)
    rw [← pow_add, show (1536 : ℕ) = 32 + 1504 from rfl, pow_add (2 : ℝ≥0∞) 32, ← mul_assoc, one_div,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  have b : (1 / 2 ^ 32 : ℝ≥0∞) = .ofReal (1 / 2 ^ 32) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  refine (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right a _))).trans ?_
  rw [← mul_add, ← mul_add, b, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_eq_mul_inv (n : ℝ), ← Real.rpow_neg zero_le_two]
  exact mul_le_mul_of_nonneg_left (le_trans (by simp only [Moulin.P]; norm_num) Find.two_rpow_low) n.cast_nonneg
def Void (y : RunSummary G) : Prop := ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty
end MoulinMajority.ByteBlame.Finding
