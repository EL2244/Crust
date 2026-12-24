import Block.Statement.Composed
import Block.Statement.Quantum
import Common.Threshold.Refused.Statement.Bearing
/-! # Blocks over ideal preprocessing: refused or ignored commands to reshare do not void the bounds

As in MoulinUnaided/Refused/Statement, a forgery counts under each key that an honest party generated, whatever commands were
given. The scheme, the play, the moment at which a message counts as signed, the reductions and the bounds are those of
Statement/Claims, Composed and Quantum.

The resource refuses each session on a committee with T corrupt parties or more (Prep.name).
No real party can make this test, since it reads the corrupt set. It stands for a premise on the deployment: no honest
holder deals toward such a committee, and no honest party runs another session on one, as with a list of fit committees
that is fixed ahead (Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. In the protocol
a true move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the
move with the key. By reading, the same test keeps the line fit, which no claim states. So this test alone bounds the corrupt parties here.

Only the claims below are restated here. Refused/Forms restates the endings at the stock signer and in numbers, the tossed
coin, real messages and many keys. The engine and the ties to code keep the loss by commands unless a folder Refused of
their own restates them. -/
noncomputable section
namespace Block.Refused
open Classical Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery lines18)

/-- The chance of a forgery, where no command makes the key count as lost. -/
def forgery [Kit] (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  (model Q).adv (.random IdealSigner.Oracle.law) C ((model Q).bearing.unanswered 4) A
/-- Block.ToCore and Block.Online for this chance, which is at least the chance in the game as it stands. -/
def Online : Prop := ∀ [Kit] Q C A, Block.forgery Q C A ≤ forgery Q C A ∧ (Q.names = 1 →
  forgery Q C A ≤ (Core.game Q).chance (toCore Q C A) ∧
  forgery Q C A ≤ (MoulinTracked.Signer.game Q.signer .message).chance (Core.simulator Q (toCore Q C A)) + Q.checks)
/-- Block.Secure for this chance. -/
def Secure [kit : Kit] (N : ℕ) (l : Loss) : Prop := ∀ Q C A α n M, kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Within Q A α n M →
  forgery Q C A ≤ bound l Q.resharings α (toLattices Q.signer (reduction Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ bound l Q.resharings α (toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512) + Q.extra n M
open Block.Quantum in
/-- Block.Quantum.Secure for this chance. -/
def QuantumSecure [kit : Kit] (N : ℕ) (l : Loss) : Prop := ∀ Q C 𝒜 α q d h M, Range Q N → Inside Q 𝒜 α q d h M →
  let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toLattices Q.signer B) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toForgery Q.signer B + searched q d h M) + added Q q d h M
/-- Block.Lines and Block.WideLines for this chance: blocks of 238 attempts on lines in 18 directions, at the scales 5 and
20 and at the scales 6 and 24. -/
def Lines : Prop := (@Secure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- Block.Quantum.Lines for this chance. -/
def QuantumLines : Prop :=
  (@QuantumSecure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @QuantumSecure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @QuantumSecure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @QuantumSecure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The game of this chance as code around the adversary. -/
def game [Kit] (Q : Caps) (C : Finset ℕ) := { Block.Quantum.game Q C with last := (model Q).bearing.unanswered 4 }
open Block.Quantum _root_.Quantum in
/-- Block.Quantum.Played for this chance: the chance of the shadow is the chance by Born's rule. -/
def Played : Prop := ∀ [Kit] Q C, (∀ A, forgery Q C A = (Env.random IdealSigner.Oracle.law).Pr ((Refused.game Q C).run A ())) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random IdealSigner.Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (Refused.game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
end Block.Refused
