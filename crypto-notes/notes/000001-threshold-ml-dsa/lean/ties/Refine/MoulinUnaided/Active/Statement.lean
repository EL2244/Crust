import Refine.MoulinUnaided.Statement.Game
import Refine.Feed.Reading
import MoulinUnaided.Refused.Active.Statement
import MoulinUnaided.Witness.ActivePlay
/-! # The game with an active network, with the code's messages after the final check

This is the game of MoulinUnaided.Statement.Active with one change. After the engine's final check the parties are the machines
of Statement/Game, on translated calls. The adversary, the engine's parties on real messages, the exchange of keys through the
KEM, the compiler to pads, tags and commitments, the rules and the goals are the model's, with all limits that
that file lists. The model also keeps what Statement/Game leaves to it: the order of rounds, the spent attempts, the consent, the verifier,
the key and the sums that a party stores, the Lagrange weights, the pad on the share of s₁ and the test that check shares sum to 0.
The claims on the game are for a lenient set-up, which runs the model's step wherever the code does not take the values: a wide mask above
2^61, a committee of another size, a message too long for a slice, and the other cases of Statement/Game. Takes says that the code always takes the dithers and shares that the engine hands
over, and the wide masks under a premise. Strict states the claims for each set-up, with no such premise. No claim here runs the code of the engine, of
the programs or of the sessions on bytes. -/
noncomputable section
namespace Refine.MoulinUnaided.Active
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools Stream AtCaps)
open EngineWire (Limits naming)
open IdealSigner (Oracle)
variable (S : Setup) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}

/-- The step of `heard`, with the step on code in place of the model's. -/
def step (i k : ℕ) (x : Command τ ⊕ In) (m : State × Set ℕ) :=
  Prog.via (Q' := (Ora (Z.setup C R) ⊕ JoinedWhole.Want Q T.engine) ⊕ Act rounds Val F)
    (R' := Two (Two (Ora.Ans _) (JoinedWhole.Want.Ans Q T.engine)) (Act.Ans rounds))
    (fun | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret)
    (if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
      if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
        (fun r => (r.1, r.2, insert k m.2)) <$> (Played.step S i k m.1.1 m.1.2 x).via (JoinedWhole.pass Q T.engine)
      else pure ((none, []), m))
/-- The machines on code, under the compiler to real messages. -/
def machines : Feed.Code (Unkeyed (heard Q T L n) T.suite) :=
  .unkeyed (heard Q T L n) T.suite (State × Set ℕ) (fun _ m => ((m.1, fun _ => none), m.2)) fun i k x _ m => step S Q T i k x m
variable {Q T L n} {κ : Capsule K₀} {σ : Slots}
/-- `Active.game` on these machines. -/
def game (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  ((machines S Q T L n).readGame (capped _ Q) C (logged win) (upward A)).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  Crossed.chance party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) (game S win A) (.random Oracle.law)
/-- The chance of a forgery, for the win that commands to reshare do not void (MoulinUnaided/Refused/Active). A read under a missing pair key voids it. -/
def forgery (A : Player Q T L n κ σ X (Forgery τ)) : ℝ := chance S party F₀ Ψ ((board Q T L n).bearing.unanswered 4) A

/-- **The game on the code has the value of the model's game**, for each goal on the log, if the set-up is lenient. -/
def SameGame : Prop := ∀ (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ win (A : Player Q T L n κ σ X α), S.lenient →
  chance S party F₀ Ψ win A = _root_.MoulinUnaided.Active.chance party F₀ Ψ win A
/-- **The bounds carry over**: those of Active.Refused.Secure, with the same solvers. -/
def Carried : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ (S : Setup) α, S.lenient → Z.Ok C →
  Injective party → Q.names = 1 → IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 →
  let D := reduction Q C (reduce party F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := Refused.total party F₀ Ψ A s m (w + p) (signer + Q.extra k M)
  forgery S party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery S party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps and premises of Active.Refused.Figure, which also counts the advantages. -/
def Figured : Prop := Always fun Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ (S : Setup) ε ε', S.lenient → Z.Ok C →
  Injective party → AtCaps Q Z L n k m w p → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) (_root_.MoulinUnaided.Active.game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ A)
  let rest := 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68
  forgery S party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery S party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
/-- **The code takes what the engine hands over.** Each part that handed gives has dithers within the code's bound and shares in F_P
wherever the code holds one there, whatever the engine's outputs are. Its wide masks are within the bound if those of the outputs are, and the
sampler of the chain (13, 0), which a party of the engine runs for them, stays within it. Each committee of a fit list has a size that the code takes. No claim follows
a wide mask from its draw to the outputs. -/
def Takes : Prop := (∀ (Z : Members) C R v (e : Engine.Outputs (Z.setup C R)), ∀ f ∈ (handed v e).support, ∀ i,
    Fits (f i) ∧ KeyingFits { f i with wide := 0 } ∧ ((∀ j l, (e.wide j l).natAbs ≤ 2 ^ 61) → KeyingFits (f i))) ∧
  (∀ x ∈ (Sampler.wide (13, 0)).support, x.natAbs ≤ 2 ^ 61) ∧ ∀ (Z : Members) C ρ, Z.Ok C → (Z.com ρ).parties.Nonempty → Sized (Z.com ρ)
open OneKey.Played (caps limits Codes relay forger) in
/-- **The game can be played and won.** In a lenient set-up the relay of MoulinUnaided/Witness/ActivePlay reaches a valid signature and its forger wins,
each with a positive chance along the model's path. The claim does not show that the code, and not the model's step in its place, formed the
messages. Delivers of Statement/Game shows that for the game over ideal preprocessing. -/
def Playable : Prop := ∀ (S : Setup) T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, S.lenient → Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance S party F₀ Ψ (board caps T limits 4).delivered (Played.handing a b (relay T num msg)) ∧
    0 < forgery S party F₀ Ψ (Q := caps) (L := limits) (n := 4) (Played.handing a b (forger T num msg))
end Refine.MoulinUnaided.Active
