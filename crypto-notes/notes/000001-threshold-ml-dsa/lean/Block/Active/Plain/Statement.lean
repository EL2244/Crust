import Block.Active.Statement.Game
import Block.Plain.Statement
/-! # On real messages, the bound for blocks covers the win that reads no command to reshare

The win `Block.Plain.early` reads neither the key's line nor the threshold: a signature counts if it is valid under a key that an honest
party generated, and each request on its message in which an honest party took part has an honest signer that did not. In the game of
`Block/Active` this win is no more likely than `forgery`, for each adversary. The claim rests on the test at the hand-over after the final
check, which names no session on a committee with `T` corrupt parties or more, as `Block/Plain` says. A read under a key
that was not made still voids this win (`Block/Active/Keyed` removes this clause). -/
noncomputable section
namespace MoulinBlock.Active.Plain
open Common Common.Threshold Common.Channels Moulin Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinTracked.Signer (toLattices toForgery)

section
variable [Params] {O : Type} {RO : O → Type}
/-- `Block.Plain.Unsigned` and `Block.Plain.early`, for a scheme on any oracles. -/
def Unsigned {S : Scheme τ O RO} (w : Log S) (msg : Bytes) : Prop :=
  ∀ r : Request τ, r.msg = msg → (∃ c, w.Answered c r) → ∃ c ∈ r.signers, ¬ w.Corrupt c ∧ ¬ w.Answered c r
def early (S : Scheme τ O RO) : Goal S (Forgery τ) := fun f g => do
  pure ((← S.verify g.log.pub f.origin.key f.msg f.sig) ∧ g.log.Born f.origin ∧ Unsigned g.log f.msg)
end
/-- On the oracles of the scheme it is that win. -/
def Same : Prop := ∀ [Params] (S : Scheme τ IdealSigner.Oracle IdealSigner.Oracle.Answer), early S = Block.Plain.early S
/-- **The plain win is covered.** -/
def Covered : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] party F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)),
  chance party F₀ Ψ (early _) A ≤ forgery party F₀ Ψ A
/-- The bound of `Active.InNumbers` for this win. -/
def InNumbers [Params] (c e : ℝ) : Prop := Always fun Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k s h m w q _ => ∀ ε ε' r μ, Z.Ok C → Injective party →
  AtCaps Q L n k s h m (w + q) → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  MoulinUnaided.Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random IdealSigner.Oracle.law) ε ε' →
  Hard party F₀ A r μ → let D := reduction Q C (reduced party F₀ A)
  ∀ Y ∈ [toLattices Q.signer D + 1 / 2 ^ 4000, toForgery Q.signer D + 1 / 2 ^ 300], chance party F₀ Ψ (early _) A ≤
    c * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ A + 0.7 / 2 ^ 66
/-- **In numbers**, at both parameter sets. -/
def Figure : Prop := @InNumbers .small 1.062 0.9991 ∧ @InNumbers .large 1.092 0.999
end MoulinBlock.Active.Plain
