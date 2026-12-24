import Refine.MoulinUnaided.Strict.Keyed
import MoulinUnaided.Refused.Plain.Moved.Main
/-! # The figure on the code for the win that neither commands nor missing keys void -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools AtCaps)
open IdealSigner (Oracle)

/-- **The figure of MoulinUnaided/Refused/Keyed, at 2^190 calls, for the game on the code behind the screen**, in each set-up. It holds for the win of that folder and for the win of
MoulinUnaided/Refused/Plain/Moved, which reads no command, line or threshold. -/
def Screened : Prop := ∀ (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ (Ψ : MadeKeys.Storing T) (A : Player Q T L n κ σ X (Forgery τ)) k s m w p ε ε', Slices A →
  let B := Keyed.screened party A; let win := (board Q T L n).bearing.unanswered 4
  Level.Wide A k s m w p → Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 →
  σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard (π := plan T) party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) (_root_.MoulinUnaided.Active.game win B) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ B)
  let rest := 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ B + Refused.collisions party F₀ B + 1 / 2 ^ 68
  ∀ goal ∈ [win, Plain.Moved.won], let forgery := (Env.random Oracle.law).Pr (Crossed.unvoided (π := plan T) party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) (Refine.MoulinUnaided.Active.game S goal B))
  forgery ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
theorem screened : Screened := fun S Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p ε ε' ok => by
  intro B win h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ D rest goal mem
  rw [unvoided S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  rcases List.mem_cons.1 mem with rfl | mem
  · exact Refused.Keyed.figure Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  · obtain rfl := List.mem_singleton.1 mem
    exact Plain.Moved.Main.figure Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
end Refine.MoulinUnaided.Strict
