import Refine.MoulinBlock.Active.Proof.Same
import Block.Active.Main
import Block.Active.Plain.Main
/-! # The bounds and figures pass to the game on code -/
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
theorem below [Grade] {S : Setup} {Q} {Z : Members} {C R} {T : Tools (Z.setup C R)} {L n} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
    [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party F₀ Ψ} {A : Player Q T L n κ σ X (Forgery τ)} (ok : S.lenient) {win}
    (h : win ∈ wins) : chance S party F₀ Ψ win A ≤ forgery party F₀ Ψ A := by
  rw [sameGame S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  rcases List.mem_pair.1 h with rfl | rfl
  exacts [le_rfl, Plain.Main.covered Q Z C R T L n K₀ X κ σ party F₀ Ψ A]
theorem secure_of [Grade] {N l} (e : _root_.MoulinBlock.Active.Secure N l) : Secure N l :=
  fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d b _ a ok h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ hw =>
    have := e Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d b a h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    ⟨(below ok hw).trans this.1, (below ok hw).trans this.2⟩
theorem numbers_of [Grade] {c e} (f : _root_.MoulinBlock.Active.InNumbers c e) : InNumbers c e :=
  fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d b _ ε ε' r μ ok h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y _ hw =>
    (below ok hw).trans (f Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d b ε ε' r μ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y)
theorem carried : Carried := have s := Main.secure
  ⟨⟨@secure_of ⟨.small⟩ _ _ s.1.1, @secure_of ⟨.small⟩ _ _ s.1.2⟩, @secure_of ⟨.large⟩ _ _ s.2.1, @secure_of ⟨.large⟩ _ _ s.2.2⟩
theorem figured : Figured := ⟨@numbers_of ⟨.small⟩ _ _ Main.figure.1, @numbers_of ⟨.large⟩ _ _ Main.figure.2⟩
end Refine.MoulinBlock.Active
