import MoulinCores.Proof.Sampled.Game
import MoulinCores.Proof.Sampled.Chains

/-! # The bound with sampled noise -/
namespace MoulinCores
open Common Real

theorem sampledNumbers (h₁ : Dominated) (h₂ : Noise) (h₃ : InNumbers) : SampledNumbers := by
  intro p d C N A h m a ok fit dev hC hQ hT calls
  obtain ⟨e, c⟩ := h₁ p C N d.draw roundings _ A ok hC (h₂ p d ok fit dev)
  have b := h₃ p C N (moving roundings A) h m a ok hC hQ hT (c h m calls)
  refine e.trans (mul_le_mul ?_ b ENNReal.toReal_nonneg (exp_pos _).le)
  have q : (N.tries : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hQ
  have e89 : bits 89 = 1 / 2 ^ 89 := by exact_mod_cast bits_nat 89
  have e22 : bits 22 = 1 / 2 ^ 22 := by exact_mod_cast bits_nat 22
  rw [← exp_nat_mul, e89, e22]
  refine exp_le_exp.2 ?_
  push_cast
  have t : (0 : ℝ) ≤ p.T := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right q t]

end MoulinCores
