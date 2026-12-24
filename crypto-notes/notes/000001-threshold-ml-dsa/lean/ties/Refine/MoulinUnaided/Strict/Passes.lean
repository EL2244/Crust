import Refine.MoulinUnaided.Strict.Keyed
import Refine.MoulinUnaided.Strict.Main
/-! # The code signs behind the screen, and the game there can be won -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey.Played (caps limits Codes relay forger)
open IdealSigner (Oracle)

/-- **The relay and the forger of `Playable` in the game of `Screened`**, in each set-up, each with a positive chance along one path. The win of the forger is the first of that claim. -/
def Passes : Prop := ∀ (S : Setup) T num (msg : Bytes) (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) a b,
  msg.length ≤ Aeneas.Std.Usize.max → Codes T num → party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  let A : Player caps T limits 4 κ σ X _ := Played.handing a b (relay T num msg); let B : Player caps T limits 4 κ σ X _ := Played.handing a b (forger T num msg)
  let chance (D : Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) OneKey.Stream) :=
    (Env.random Oracle.law).Pr (Crossed.unvoided (π := plan T) party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) D)
  Slices A ∧ Slices B ∧ 0 < chance (Refine.MoulinUnaided.Active.game S (board caps T limits 4).delivered (Keyed.screened party A)) ∧
    0 < chance (Refine.MoulinUnaided.Active.game S ((board caps T limits 4).bearing.unanswered 4) (Keyed.screened party B))
theorem passes : Passes := fun S T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b h h₁ h₂ h₃ h₄ => by
  intro A B chance
  obtain ⟨x, y, -⟩ := Main.playable S T num msg K₀ X κ σ party F₀ Ψ a b h h₁ h₂ h₃ h₄
  have k := Refused.Keyed.passes T num msg K₀ X κ σ party F₀ Ψ a b h₁ h₂ h₃ h₄
  exact ⟨x, y, k.1.trans_eq (unvoided S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ A x).symm,
    k.2.trans_eq (unvoided S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ B y).symm⟩
end Refine.MoulinUnaided.Strict
