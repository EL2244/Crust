import Block.Active.Free.Statement
import Moulin.IdealSigner.ReadsOn.Statement
/-! # Moulin in blocks where SampleInBall reads on

The figure holds for each run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). The oracles are those of the ideal signer. -/
noncomputable section
namespace MoulinBlock.ReadsOn
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined Active
open MoulinUnaided (Octets)
open MoulinBlock.Active.Keyed (screened Few)
open MoulinTracked.Signer (toLattices toForgery)
open IdealSigner (Oracle)
open IdealSigner.ReadsOn (hash)

/-- The step, for k oracle calls and s steps of honest parties. A step makes at most 39 oracle calls and the verifier 5. The count takes one more step for each block. -/
def Step : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
  (A : Player Q T L n κ σ X (Forgery τ)) k s h m w q d, Few A k s h m w q d →
  _root_.ReadsOn.Within hash (MoulinUnaided.Crossed.unvoided party F₀ Ψ.prf (flat T) (Free.game party (Plain.early _) A))
    (Free.chance party F₀ Ψ (Plain.early _) A + (k + 39 * (s + Q.blocks) + 5 : ℕ) / 2 ^ 425)
/-- The figure of `Free.InNumbers`. -/
def InNumbers [Params] (c e : ℝ) : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n) (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
  (A : Player Q T L n κ σ X (Forgery τ)) k s h m w q d ε ε' r μ,
  let B := screened party (Free.taken A)
  Few A k s h m w q d → Z.Ok C → Injective party → AtCaps Q L n k (s + Q.blocks) h m (w + q) → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 →
  MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  MoulinUnaided.Crossed.Hard party F₀ Ψ.prf (flat T) (Active.game ((board Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' → Hard party F₀ B r μ →
  let D := reduction Q C (reduced party F₀ B)
  ∀ Y ∈ [toLattices Q.signer D + 1 / 2 ^ 4000, toForgery Q.signer D + 1 / 2 ^ 300],
    _root_.ReadsOn.Within hash (MoulinUnaided.Crossed.unvoided party F₀ Ψ.prf (flat T) (Free.game party (Plain.early _) A))
      (c * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ B + 0.7 / 2 ^ 66 +
        (k + 39 * (s + Q.blocks) + 5 : ℕ) / 2 ^ 425)
/-- The figure of `Free.Figure`, at both parameter sets. -/
def Lead : Prop := @InNumbers .small 1.062 0.9991 ∧ @InNumbers .large 1.092 0.999
end MoulinBlock.ReadsOn
