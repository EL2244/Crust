import Refine.MoulinBlock.Statement.Game
import Refine.MoulinBlock.Statement
import Block.Refused.Forms.Statement
/-! # The games on the code of blocks, for the win that commands to reshare do not void

The claims of Statement/Game on forgery, for the win of Block/Refused, in which a forgery counts under each key
that an honest party generated, whatever commands were given. Each definition is the original one with the same name, with
the goal of Model.bearing in place of the goal of the model. The code, the relay and the limits of the original claims stay.
Only the wins on forgery change.

The resource refuses each session on a committee with T corrupt parties or more, key generations and batches among them
(Prep.name). No real party can make this
test, since it reads the corrupt set. It stands for a premise on the deployment: no honest holder deals toward such a
committee, and no honest party runs another session on one, as with a list of fit committees that is fixed ahead
(Members.Ok in Block/Joined). No claim derives the test from this premise. The resource also deals nothing to
corrupt receivers, which is sound only below T of them, so no run of these games is a true move to such a
committee. In the protocol a true
move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the move
with the key. A holding of the line with T corrupt parties still excuses each message (Bearing). By reading, the same test
keeps the line fit, which no claim states. So this test alone bounds the corrupt parties here.
By reading, the crate keeps no such list. The games run the calls of moulin-unaided that form the messages of a resharing, but not its module
reshare, whose test of a new committee does not read who is fit, so the caller carries this premise, with the consent that section 1 of specs/moulin-unaided.md
asks for a resharing. Without the premise the claims of Statement/Game remain, in which one command toward such a committee, beside T - 1 corrupt parties, makes
the key count as lost.

Only the claims below are restated. Refused/Joint restates the joined game on the engine. The witnesses are not restated. The clause on delivery is the original one, and one command to
reshare toward an unfit committee still voids delivery. No witness shows that a new chance is strictly larger, and no
control shows that the test is needed. "Them" in a comment means the machines on code. The comments of the definitions are the original ones. A name in them means the
definition here where there is one, and else the original one. -/
noncomputable section
section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Result Common Common.Threshold Common.Channels _root_.Moulin moulin_unaided Finset Classical Function
open _root_.MoulinUnaided (Auth assemble)
open Refine.MoulinUnaided (Setup must KeyingFits Sized)
open Refine.MoulinUnaided.Code (firstMessage seed seedCheck weights rhoOf opened openedCheck accepted conforms batchCheck pickOf)
open _root_.Block Refine.Feed
open MoulinTracked.Signer (Slot row Loss bound toLattices toForgery)
variable [g : Grade]
namespace Refused
/-- The chance of a forgery against them, when E answers the oracles. -/
def codeForgery (σ : Setup) (Q : Caps) (E : Env IdealSigner.Oracle IdealSigner.Oracle.Answer) (C : Finset ℕ)
    (A : Adversary (onCode σ Q).scheme (Forgery τ)) : ℝ :=
  (capped _ Q).adv E C ((capped _ Q).bearing.unanswered 4) A
omit g in
/-- **The game on the code is the model's game**, for forgery and for delivery, with random oracles and with any fixed
answers, if the set-up is lenient. -/
def SameGame : Prop := ∀ [Grade] σ Q C E, σ.lenient → E = .random IdealSigner.Oracle.law ∨ (∃ t, E = .fixed t) →
  (∀ A, codeForgery σ Q E C A = (model Q).adv E C ((model Q).bearing.unanswered 4) ((onCode σ Q).relay A)) ∧
  ∀ A, codeDelivery σ Q E C A = (model Q).adv E C (model Q).delivered ((onCode σ Q).relay A)
/-- It gives the solvers of Block.Secure, at the loss l of the nonce's rejection theorem. -/
def Bounded (N : ℕ) (l : Loss) : Prop := ∀ σ Q C A α n M, Counted σ Q A N n M → 1 < α → α ≤ 2 ^ 16 → n + 510 * M ≤ 2 ^ 256 →
  let B := reduction Q C ((onCode σ Q).relay A); let won := codeForgery σ Q (.random IdealSigner.Oracle.law) C A
  won ≤ bound l Q.resharings α (toLattices Q.signer B) + Q.extra n M ∧
  won ≤ bound l Q.resharings α (toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M
/-- The same at the order 2^12, with at most 2^22 resharings and 2^180 calls and moves. -/
def Figured (N : ℕ) (κ p : ℝ) (e : ℕ) : Prop := ∀ σ Q C A n M, Counted σ Q A N n M → Q.resharings ≤ 2 ^ 22 → n + M ≤ 2 ^ 180 →
  let B := reduction Q C ((onCode σ Q).relay A); let won := codeForgery σ Q (.random IdealSigner.Oracle.law) C A
  won ≤ κ * (toLattices Q.signer B + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ e + 1 / 2 ^ 71 ∧
  won ≤ κ * (toForgery Q.signer B + 1 / 2 ^ 300) ^ p + 1.05 / 2 ^ e + 1 / 2 ^ 71
omit g in
/-- **The bounds carry over**, at each set as the only set under the key. -/
def Carried : Prop :=
  (@Bounded ⟨.small⟩ (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Bounded ⟨.small⟩ (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Bounded ⟨.large⟩ (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Bounded ⟨.large⟩ (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
omit g in
/-- **In numbers.** -/
def InNumbers : Prop := (@Figured ⟨.small⟩ (2 ^ 60) 1.06 0.9991 130 ∧ @Figured ⟨.small⟩ (2 ^ 64) 1.24 0.9982 131) ∧
  @Figured ⟨.large⟩ (2 ^ 60) 1.09 0.999 128 ∧ @Figured ⟨.large⟩ (2 ^ 64) 1.37 0.9976 130
omit g in
/-- **With random oracles the game on the code is the model's there too**, so each bound on wireForgery bounds it. -/
def SameWire : Prop := ∀ [Grade] σ f Q C (A : Adversary (onWire σ f Q).scheme (Forgery τ)), σ.lenient →
  (capped _ Q).adv (.random IdealSigner.Oracle.law) C ((capped _ Q).bearing.unanswered 4) A = Block.Wire.Refused.wireForgery f Q C ((onWire σ f Q).relay A)
/-- The bounds of Block.Wire.Secure, with the cost of real messages. Moves are counted as they are relayed, which is once each. -/
def Wired (N : ℕ) (l : Loss) : Prop := ∀ σ f Q C (A : Adversary (onWire σ f Q).scheme (Forgery τ)) α n M, σ.lenient →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → let A' := (onWire σ f Q).relay A; Wire.Within f Q A' α n M →
  let B := reduction Q C (simulator 2 A'); let more := Q.extra n (5 * M) + Block.Wire.Refused.wireCost f Q C A'
  let won := (capped _ Q).adv (.random IdealSigner.Oracle.law) C ((capped _ Q).bearing.unanswered 4) A
  won ≤ bound l Q.resharings α (toLattices Q.signer B) + more ∧
  won ≤ bound l Q.resharings α (toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + more
omit g in
/-- **The bounds on real messages carry over too.** -/
def CarriedOnWire : Prop :=
  (@Wired ⟨.small⟩ (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Wired ⟨.small⟩ (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Wired ⟨.large⟩ (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Wired ⟨.large⟩ (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end Refused
end Refine.MoulinBlock
end

section
namespace Refine.MoulinBlock
namespace Refused
/-- The games on code, and their bounds. -/
def Games : Prop := SameGame ∧ SameWire ∧ Returns
def Bounds : Prop := Carried ∧ InNumbers ∧ CarriedOnWire
end Refused
end Refine.MoulinBlock
end

namespace Refine.MoulinBlock.Refused
/-- For each argument, the chances on the code are at least those of the games as they stand, over ideal channels and on
real messages. -/
def Larger : Prop := @Refine.MoulinBlock.codeForgery ≤ @codeForgery ∧
  ∀ [Grade] σ f Q C E (A : Common.Threshold.Adversary (Refine.MoulinBlock.onWire σ f Q).scheme (Common.Threshold.Forgery Block.τ)),
    (Block.capped _ Q).adv E C ((Block.capped _ Q).unanswered 4) A ≤ (Block.capped _ Q).adv E C ((Block.capped _ Q).bearing.unanswered 4) A
end Refine.MoulinBlock.Refused
