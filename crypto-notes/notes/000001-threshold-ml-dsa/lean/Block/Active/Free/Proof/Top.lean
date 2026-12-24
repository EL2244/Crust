import Block.Active.Free.Proof.Couple
import Block.Active.Free.Proof.Counts
import Block.Active.Keyed.Main
/-! # The figure -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinUnaided.Active.Keyed (Fine any)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin Z.n}
theorem numbers {c e} (f : Active.InNumbers c e) : InNumbers c e :=
  fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d ε ε' r μ b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y => by
  rw [same Q Z C R T L n K₀ X κ σ party F₀ Ψ A, Keyed.kept Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ _ Keyed.early_calls]
  exact (Plain.Main.covered Q Z C R T L n K₀ X κ σ party F₀ Ψ _).trans (f Q Z C R T L n K₀ X κ σ party F₀ Ψ _ k _ h m w q d
    ((Keyed.counts Q Z C R T L n _ K₀ X κ σ party _ k _ h m w q d).1 (counts Q Z C R T L n _ K₀ X κ σ A k s h m w q d b)) ε ε' r μ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y)
omit [Params] in
theorem figure : Figure := ⟨@numbers .small _ _ Main.figure.1, @numbers .large _ _ Main.figure.2⟩
end MoulinBlock.Active.Free
