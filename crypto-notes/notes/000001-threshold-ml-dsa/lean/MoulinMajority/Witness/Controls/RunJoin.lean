import MoulinMajority.Witness.Controls.RunPlan
noncomputable section
namespace MoulinMajority.Ablation.Game
open scoped ENNReal

theorem not_opens_of {mem : Member} {lock : Bool} (h : Beats mem lock) : ¬ OpensC Setup.Ok mem lock := by
  intro ho
  obtain ⟨G, α, ρ, U, pay, A, s, hG, hρ, hU, hlt⟩ := h
  exact absurd (ho G α ρ U pay A s hG hρ hU) (not_le.2 hlt)

theorem not_stops_of {mem : Member} {lock : Bool} (h : BeatsStop mem lock) : ¬ StopsC Setup.Ok mem lock := by
  intro ho
  obtain ⟨G, α, ρ, U, pay, A, s, aim, hG, hρ, hU, hlt⟩ := h
  exact absurd (ho G α ρ U pay A s hG hρ hU aim) (not_le.2 hlt)
end MoulinMajority.Ablation.Game
