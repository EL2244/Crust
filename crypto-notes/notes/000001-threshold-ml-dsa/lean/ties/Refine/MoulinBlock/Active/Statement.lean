import Refine.MoulinBlock.Statement.Joint
import Refine.Feed.Reading
import Block.Active.Plain.Statement
import Block.Active.Witness.Play
/-! # Blocks under an active network, with the code's messages after the final check

This is the game of Block/Active/Statement/Game with one change. After the engine's final check the parties are the machines of
Statement/Game, on translated calls. The adversary, the engine's parties on real messages, the exchange of keys through the KEM, the
compiler to pads, tags and commitments, the rules for blocks and the goals are the model's, with all limits that that file lists. The model also
keeps what Statement/Game leaves to it: the order of rounds, the spent attempts, the consent, the verifier, the key and the sums that a party
stores, the Lagrange weights, the pad on the share of s₁ and the test that check shares sum to 0. The claims on the game are for a lenient
set-up, which runs the model's step wherever the code does not take the values. Takes says which values the engine hands over. Laid says that the
engine of this game runs a block on the layout, the opened forms and the refusals that the code defines (Statement/Joint). No claim here runs the
code of the engine or of the sessions on bytes. -/
noncomputable section
namespace Refine.MoulinBlock.Active
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active Classical Function
open _root_.MoulinUnaided (Octets)
open _root_.MoulinBlock.EngineWire (Limits)
open Refine.MoulinUnaided (Setup KeyingFits Sized)
open Refine.MoulinUnaided.Wire (Wide)
open MoulinTracked.Signer (Loss bound toLattices toForgery)
open IdealSigner (Oracle)
variable [Grade] (S : Setup) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}

/-- The step of heard, with the step on code in place of the model's. -/
def step (i k : ℕ) (x : Command τ ⊕ In) (m : State × Set ℕ) :=
  Prog.via (Q' := (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act Block.rounds Val F)
    (R' := Two (Two (Ora.Ans _) (Want.Ans Q T.engine)) (Act.Ans Block.rounds))
    (fun | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret)
    (if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
      if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
        (fun r => (r.1, r.2, insert k m.2)) <$> (Played.step S i k m.1.1 m.1.2 x).via (pass Q T.engine)
      else pure ((none, []), m))
/-- The machines on code, under the compiler to real messages. -/
def machines : Feed.Code (Unkeyed (heard Q T L n) T.suite) :=
  .unkeyed (heard Q T L n) T.suite (State × Set ℕ) (fun _ m => ((m.1, fun _ => none), m.2)) fun i k x _ m => step S Q T i k x m
variable {Q T L n} {κ : Capsule K₀} {σ : Slots}
/-- The model's game on these machines. -/
def game (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    _root_.MoulinUnaided.Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  ((machines S Q T L n).readGame (capped _ Q) C (logged win) (upward A)).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (_root_.MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  _root_.MoulinUnaided.Crossed.chance party F₀ Ψ.prf (flat T) (game S win A) (.random Oracle.law)
/-- The two wins: the one that commands to reshare do not void, and the one that reads no command, line or threshold (Block/Active/Plain). -/
def wins : List (Goal (heard Q T L n).onBoard (Forgery τ)) := [(board Q T L n).bearing.unanswered 4, Plain.early _]

/-- The bounds of MoulinBlock.Active.Secure, with the same solvers. -/
def Secure (N : ℕ) (l : Loss) : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s h m w q _ => ∀ (S : Setup) α, S.lenient → Z.Ok C →
  Injective party → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 → k + 510 * (5 * s + 2 * m) ≤ 2 ^ 256 →
  let D := reduction Q C (reduced party F₀ A); let M := 5 * s + 2 * m
  let sum (signer : ℝ) := total party F₀ Ψ A s h m (w + q) (signer + Q.extra k M)
  ∀ win ∈ wins, chance S party F₀ Ψ win A ≤ sum (bound l Q.resharings α (toLattices Q.signer D)) ∧
    chance S party F₀ Ψ win A ≤ sum (bound l Q.resharings α (toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- The figure of MoulinBlock.Active.InNumbers, at its caps and premises. -/
def InNumbers (c e : ℝ) : Prop := Always fun Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k s h m w q _ => ∀ (S : Setup) ε ε' r μ, S.lenient → Z.Ok C →
  Injective party → AtCaps Q L n k s h m (w + q) → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → _root_.MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240) →
  0 ≤ ε → 0 ≤ ε' → _root_.MoulinUnaided.Crossed.Hard party F₀ Ψ.prf (flat T)
    (_root_.MoulinBlock.Active.game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' → Hard party F₀ A r μ →
  let D := reduction Q C (reduced party F₀ A)
  ∀ Y ∈ [toLattices Q.signer D + 1 / 2 ^ 4000, toForgery Q.signer D + 1 / 2 ^ 300], ∀ win ∈ wins, chance S party F₀ Ψ win A ≤
    c * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ A + 0.7 / 2 ^ 66
open Block.Active.Played (caps limits Codes relay forger handing signed) in
/-- The relay of Block/Active/Witness/Play reaches a valid signature and its forger wins, each with a positive chance along the model's path. -/
def Plays : Prop := ∀ (S : Setup) T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (_root_.MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, S.lenient → Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance S party F₀ Ψ signed (handing a b (relay T num msg)) ∧
    0 < chance S party F₀ Ψ ((board caps T limits 4).bearing.unanswered 4) (handing a b (forger T num msg))
end Refine.MoulinBlock.Active

namespace Refine.MoulinBlock.Active
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active
open _root_.MoulinUnaided (Octets)
open Refine.MoulinUnaided (Setup KeyingFits Sized)
open Refine.MoulinUnaided.Wire (Wide)
/-- **The game on the code has the value of the model's game**, for each goal on the log, if the set-up is lenient. -/
def SameGame : Prop := ∀ [Grade] (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ win (A : Player Q T L n κ σ X α), S.lenient →
  chance S party F₀ Ψ win A = _root_.MoulinBlock.Active.chance party F₀ Ψ win A
/-- **The engine of this game runs a block on the code's layout.** A block's outputs and the layouts of key generation and resharing stay the model's. -/
def Laid : Prop := Wide → ∀ [Grade] S T (Z : Members) C R n,
  (rules n : _root_.MoulinBlock.Engine.Rules (Z.setup C R)) = ⟨n, Joint.layoutOf S T⟩
/-- **The bounds carry over**, at both parameter sets. -/
def Carried : Prop := (@Secure ⟨.small⟩ (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure ⟨.small⟩ (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure ⟨.large⟩ (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure ⟨.large⟩ (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- **In numbers.** -/
def Figured : Prop := @InNumbers ⟨.small⟩ 1.062 0.9991 ∧ @InNumbers ⟨.large⟩ 1.092 0.999
/-- **The code takes what the engine hands over.** Each part that handed gives has dithers within the code's bound and shares in F_P
wherever the code holds one there, whatever the engine's outputs are. Its wide masks are within the bound if those of the outputs are. Each
committee of a fit list has a size that the code takes. No claim here follows a wide mask from its draw to the outputs. -/
def Takes : Prop := ∀ [Grade], (∀ (Z : Members) C R v (e : _root_.MoulinBlock.Engine.Outputs (Z.setup C R)), ∀ f ∈ (handed v e).support, ∀ i,
    Fits (f i) ∧ KeyingFits (keyed { f i with wide := 0 }) ∧ ((∀ j l, (e.wide j l).natAbs ≤ 2 ^ 61) → KeyingFits (keyed (f i)))) ∧
  ∀ (Z : Members) C ρ, Z.Ok C → (Z.com ρ).parties.Nonempty → Sized (committee (Z.com ρ))
/-- **The game can be played and won**, in a lenient set-up. The claim does not show that the code, and not the model's step in its place,
formed the messages. Delivers of Statement/Game shows that for the game over ideal preprocessing. -/
def Playable : Prop := @Plays ⟨.small⟩ ∧ @Plays ⟨.large⟩
end Refine.MoulinBlock.Active
