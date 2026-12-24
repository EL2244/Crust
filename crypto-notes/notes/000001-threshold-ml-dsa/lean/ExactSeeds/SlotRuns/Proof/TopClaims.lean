import ExactSeeds.SlotRuns.Proof.Top
import ExactSeeds.SlotRuns.Proof.TopReduces
import ExactSeeds.SlotRuns.Proof.TopCalls
import ExactSeeds.SlotRuns.Proof.TopFigures
import ExactSeeds.SlotRuns.Proof.TopApproved
import ExactSeeds.Main
/-! The claims that rest on the simulation. -/
namespace ExactSeeds.SlotRuns.Proof

theorem reduces : Reduces := reduces_of realizes
theorem unforgeable : Unforgeable := unforgeable_of ExactSeeds.unforgeable reduces
theorem asks : Asks := fun W Γ _ ρ C Q L _ pk => online_asks W Γ.setting L Q _ (bounded W Γ ρ C Q _) pk
theorem atSize : AtSize := fun H E Γ G ρ C cap strong brief B n fits z b h₁ h₂ h₃ h₄ =>
  (reduces H E Γ G ρ C cap _ strong B n fits b).trans (add_le_add le_rfl (runsBound Γ G n brief z h₁ h₂ h₃ h₄).le)
end ExactSeeds.SlotRuns.Proof
