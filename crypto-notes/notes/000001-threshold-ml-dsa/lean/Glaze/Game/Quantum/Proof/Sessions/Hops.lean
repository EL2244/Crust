import Glaze.Game.Quantum.Proof.Sessions.HopsFirst
import Glaze.Game.Quantum.Proof.Sessions.HopsSeeds
import Glaze.Game.Quantum.Proof.Sessions.HopsClash
import Glaze.Game.Quantum.Proof.Sessions.HopsDraws
import Glaze.Game.Quantum.Proof.Sessions.HopsFactor
/-! # From the first desk to the last -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common Common.Hop Desks

theorem hops : Hops := by
  intro Γ U D v w sg b c o m
  have h₁ := first_le U D o
  have h₂ := keys_near U D _ w b c
  have h₃ := seeds_near U D _ w b c
  have h₄ := clash_le U D _ w b c o
  have h₅ := draws_le U D w c o
  have h₆ := factor_le U D _ w b c
  simp only [Gains.under, max_self, one_mul, ← two_mul] at h₂ h₃ h₄ h₆
  obtain ⟨-, e₁, -⟩ := sg 1 (2 * w) 0 (m.choose 2 / 2 ^ 256) (by positivity)
  obtain ⟨x₂, e₂, -⟩ := sg 1 (2 * w) 0 (1 / 2 ^ 256) (by positivity)
  have p₂ : 0 ≤ desk₂ U D := ENNReal.toReal_nonneg
  have p₃ : 0 ≤ desk₃ U D := ENNReal.toReal_nonneg
  have h := chains.2.1 _ _ _ _ _ _ _ p₂ (add_nonneg p₃ e₂) (add_nonneg e₁ (by positivity)) x₂ h₂ h₃
  have n : (w : ℝ) / 2 ^ 512 ≤ 2 * w / 2 ^ 512 := by gcongr; linarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl ((Real.sqrt_le_sqrt h₁).trans h)
end Glaze.Game.Quantum.Sessions
