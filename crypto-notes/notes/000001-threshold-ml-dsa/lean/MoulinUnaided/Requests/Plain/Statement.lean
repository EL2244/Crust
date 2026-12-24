import MoulinUnaided.Requests.Tries.Witness
/-! # Lists of attempts and many tries on real messages, for a win that reads no command to reshare, line or threshold

The game is that of Requests/Tries, with all its limits, and the win is that of Refused/Plain/Moved. A signature counts if it is valid under a key that an honest party generated
in any try, and each request on its message under this key that a party answered (it sent round 1 for the list), in any committee and with any list, has an honest signer that did not. So it counts if no honest
party was asked to sign the message, however the key moved. The claims rest on the test at the hand-over after the final check, which names no session on a committee with T corrupt
parties or more. No party can make this test. Under Members.Ok it refuses nothing (Refused/Solvers, Blind), since the engine runs only on the fixed list of fit committees. -/
noncomputable section
namespace MoulinUnaided.Requests.Tries.Plain
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ')
open OneKey (AtCaps)
open EngineWire (naming)
open IdealSigner (Oracle)

section
variable {O : Type} {R : O → Type} {S : Scheme τ' O R}
def Unsigned (w : Log S) (f : Forgery τ') : Prop :=
  ∀ r : Request τ', r.share.key = f.origin.key → r.msg = f.msg → (∃ c, w.Answered c r) → ∃ c ∈ r.signers, ¬ w.Corrupt c ∧ ¬ w.Answered c r
def won : Goal S (Forgery τ') := fun f g => do
  pure ((← S.verify g.log.pub f.origin.key f.msg f.sig) ∧ g.log.Born f.origin ∧ Unsigned g.log f)
/-- This win, after party 0 has answered the request. -/
def wonAfter : Goal S (Forgery τ' × Request τ') := fun x g => do pure ((← won x.1 g) ∧ g.log.Answered 0 x.2)
end
/-- **The chance of Requests/Tries covers this win**, so the bounds of `ToScheme` and `Secure` there hold for it. -/
def Covered : Prop := ∀ G Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ')), chance (G := G) party F₀ Ψ won A ≤ forgery G party F₀ Ψ A
/-- **The figure of Requests.Tries.Figure for this win**, with its caps, premises and solvers. -/
def Figure : Prop := Always fun G Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε', let B := screened party A
  Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) →
  0 ≤ ε → 0 ≤ ε' → Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  let D g := reduction Q C (atKey g C (Lists.Keys.unlist C (reduce G party F₀ B))); let ν := naming L (Z.setup C R)
  let rest := 2 ^ 38 * (ε + 3 * ε') + lattices G party F₀ B + collisions G party F₀ B + 1 / 2 ^ 68 + G / 2 ^ 71
  32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  chance (G := G) party F₀ Ψ won A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toLattices Q.signer (D g) + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  chance (G := G) party F₀ Ψ won A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toForgery Q.signer (D g) + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
open OneKey.Played (limits) in
open Played (caps Codes handing half) in
/-- **This win can be reached behind the screen**, with one try: by a bet on another message after the rounds of a request with a list, of which the goal reads only
that party 0 answered it, and by a bet on the message of a request
that one of its two honest signers has answered. The chances are positive along one path, on which the key, the matrix and the nonces are 0 and the hash is constant.
No move of the key and no second try is played. -/
def Wins : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ u v, Codes T num →
  party (σ.host u) = 1 → party (σ.host v) = 0 → κ.failure < 1 / 2 → ∀ l : List Slot, l.Nodup → (∀ b ∈ l, b.1 = 0) → ∀ a ∈ l,
  (∀ msg' ≠ msg, 0 < chance (G := 1) (Q := caps) (L := limits) (n := 4) party F₀ Ψ wonAfter (handing u v (Played.second T num msg l a msg'))) ∧
    0 < chance (G := 1) (Q := caps) (L := limits) (n := 4) party F₀ Ψ wonAfter (handing u v (half T num msg l))
end MoulinUnaided.Requests.Tries.Plain
