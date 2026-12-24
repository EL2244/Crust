import Refine.MoulinBlock.Active.Free.Proof.Same
import Block.Active.Free.Main
/-! # The figure passes to the game on code -/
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
theorem numbers_of [Grade] {c e} (f : _root_.MoulinBlock.Active.Free.InNumbers c e) : InNumbers c e :=
  fun S Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d ε ε' r μ ok => by
  rw [sameGame S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  exact f Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d ε ε' r μ
theorem figured : Figured := ⟨@numbers_of ⟨.small⟩ _ _ _root_.MoulinBlock.Active.Free.Main.figure.1, @numbers_of ⟨.large⟩ _ _ _root_.MoulinBlock.Active.Free.Main.figure.2⟩
end Refine.MoulinBlock.Active.Free
