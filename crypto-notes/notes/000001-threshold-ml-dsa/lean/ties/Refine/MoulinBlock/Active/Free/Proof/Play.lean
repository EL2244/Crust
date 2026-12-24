import Refine.MoulinBlock.Active.Free.Proof.Same
import Block.Active.Free.Played
/-! # The model's paths pass to the game on code -/
set_option maxRecDepth 8000
noncomputable section
namespace Refine.MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active Classical Function
open _root_.MoulinUnaided (Octets)
open _root_.MoulinBlock.EngineWire (Limits)
open _root_.MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few sided)
open _root_.MoulinBlock.Active.Free (Heard Barred cited opened taken)
open Refine.MoulinUnaided (Setup)
open IdealSigner (Oracle)
open Refine.Feed
theorem plays_of [Grade] (p : _root_.MoulinBlock.Active.Free.Plays) : Plays := fun S T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b ok h₁ h₂ h₃ h₄ => by
  rw [sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ ok, sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ ok]
  exact p T num msg K₀ X κ σ party F₀ Ψ a b h₁ h₂ h₃ h₄
theorem playable : Playable := ⟨@plays_of ⟨.small⟩ _root_.MoulinBlock.Active.Free.Main.passes.1, @plays_of ⟨.large⟩ _root_.MoulinBlock.Active.Free.Main.passes.2⟩
end Refine.MoulinBlock.Active.Free
