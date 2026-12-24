import Refine.MoulinBlock.Active.Proof.Same
import Block.Active.Witness.Main
/-! # The model's paths pass to the game on code -/
set_option maxRecDepth 8000
noncomputable section
namespace Refine.MoulinBlock.Active
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active Classical Function
open _root_.MoulinUnaided (Octets)
open _root_.MoulinBlock.EngineWire (Limits)
open Refine.MoulinUnaided (Setup KeyingFits Sized InPrime)
open Refine.MoulinUnaided.Active (near_via inPrime_zero inPrime_held small_zero wide_le wide_zero)
open IdealSigner (Oracle)
open Refine.Feed
theorem plays_of [Grade] (p : Block.Active.Played.Plays) : Plays := fun S T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b ok h₁ h₂ h₃ h₄ => by
  rw [sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ ok, sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ ok]
  exact p T num msg K₀ X κ σ party F₀ Ψ a b h₁ h₂ h₃ h₄
theorem playable : Playable := ⟨@plays_of ⟨.small⟩ Block.Active.active_passes.1, @plays_of ⟨.large⟩ Block.Active.active_passes.2⟩
end Refine.MoulinBlock.Active
