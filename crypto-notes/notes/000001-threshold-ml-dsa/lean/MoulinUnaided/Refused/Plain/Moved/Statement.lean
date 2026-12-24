import MoulinUnaided.Refused.Plain.Statement
import MoulinUnaided.Refused.Keyed.Statement
/-! # The bounds on real messages cover a win that reads no command, line or threshold

The win of Refused/Active still excuses each message once a holding on the key's line has T corrupt parties. Here a signature counts if it is valid under a key that an
honest party generated, and each request on its message under this key that a party answered, in any committee, has an honest signer that did not. So it counts if no honest party was
asked to sign the message, however the key moved. The claims rest on the test at the hand-over after the final check, which names no session on a committee with T corrupt parties
or more. No party can make this test. Under Members.Ok it refuses nothing (Refused/Solvers, Blind), since the engine runs only on the fixed list of fit committees. -/
noncomputable section
namespace MoulinUnaided.Plain.Moved
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Active
open OneKey (Tools AtCaps)
open IdealSigner (Oracle)

section
variable {O : Type} {R : O → Type} {S : Scheme τ O R}
def Unsigned (w : Log S) (f : Forgery τ) : Prop :=
  ∀ r : Request τ, r.share.key = f.origin.key → r.msg = f.msg → (∃ c, w.Answered c r) → ∃ c ∈ r.signers, ¬ w.Corrupt c ∧ ¬ w.Answered c r
def won : Goal S (Forgery τ) := fun f g => do
  pure ((← S.verify g.log.pub f.origin.key f.msg f.sig) ∧ g.log.Born f.origin ∧ Unsigned g.log f)
end
/-- **The chances of Refused/Active and Refused/Keyed cover this win.** -/
def Covered : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)),
  chance party F₀ Ψ won A ≤ Active.Refused.forgery party F₀ Ψ A ∧ Keyed.chance party F₀ Ψ won A ≤ Keyed.forgery party F₀ Ψ A
/-- **The figure of Keyed.Figure for this win**, at 2^190 calls and behind the screen, where no missing key voids it. -/
def Figure : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)) k s m w p ε ε', let B := Keyed.screened party A
  Level.Wide A k s m w p → Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 →
  σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ B)
  let rest := 2 ^ 38 * (ε + 3 * ε') + Active.Refused.lattices party F₀ B + Active.Refused.collisions party F₀ B + 1 / 2 ^ 68
  Keyed.chance party F₀ Ψ won A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  Keyed.chance party F₀ Ψ won A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
open OneKey.Played (caps limits Codes) in
/-- **This win can be reached**, by the forger of Plain.Split, after a batch and one answered request on its message. No move of the key is played. -/
def Wins : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance party F₀ Ψ (Q := caps) (L := limits) (n := 4) won (Played.handing a b (halfway T num msg))
end MoulinUnaided.Plain.Moved
