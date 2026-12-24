import ExactSeeds.Shares.Proof.Top
import ExactSeeds.Shares.Proof.TopReduces
import ExactSeeds.Shares.Proof.TopCalls
import ExactSeeds.Shares.Proof.TopFigures
import ExactSeeds.Shares.Proof.TopApproved
import ExactSeeds.Main
/-! The claims that rest on the simulation. -/
namespace ExactSeeds.Shares.Proof

theorem reduces : Reduces := reduces_of realizes
theorem unforgeable : Unforgeable := unforgeable_of ExactSeeds.unforgeable reduces
theorem asks : Asks := fun W Γ _ ρ C Q L _ pk => online_asks W Γ.setting L Q _ (bounded W Γ ρ C Q _) pk
theorem atSize : AtSize := fun H E Γ G ρ C cap strong B n v e c z b h₁ h₂ h₃ h₄ =>
  have w := runsBound Γ G n z h₁ h₂ h₃ h₄
  (reduces H E Γ G ρ C cap (Common.q ^ 11) strong B n ⟨v, e, c, by norm_num [Common.q], w.1⟩ b).trans (add_le_add le_rfl w.2.le)
end ExactSeeds.Shares.Proof
