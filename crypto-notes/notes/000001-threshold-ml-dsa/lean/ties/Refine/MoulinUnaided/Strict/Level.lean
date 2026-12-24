import Refine.MoulinUnaided.Strict.Proof.Game
import MoulinUnaided.Refused.Level.Main
/-! # The figure on the code at the work at which the level is read -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools AtCaps)
open IdealSigner (Oracle)

/-- **The figure of MoulinUnaided/Refused/Level, at 2^190 calls, for the game on the code**, in each set-up. -/
def AtLevel : Prop := ∀ (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)) k s m w p ε ε', Slices A →
  Level.Wide A k s m w p → Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 →
  σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) (_root_.MoulinUnaided.Active.game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ A)
  let rest := 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68
  Refine.MoulinUnaided.Active.forgery S party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  Refine.MoulinUnaided.Active.forgery S party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
theorem at_level : AtLevel := fun S Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p ε ε' ok => by
  unfold Active.forgery; rw [sameGame S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  exact Refused.Level.figure Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p ε ε'
end Refine.MoulinUnaided.Strict
