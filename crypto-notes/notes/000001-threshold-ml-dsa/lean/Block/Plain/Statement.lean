import Block.Sizes.Statement
import Block.Refused.Statement
/-! # The bounds for blocks cover a win that reads no command to reshare

The win of Model.bearing still excuses each message once a holding on the key's line has T corrupt parties. Here the win reads neither
the line nor the threshold. A signature counts if it is valid under a key that an honest party generated, and each request on its message
in which an honest party took part has an honest signer that did not. So it counts if no honest party was ever asked to sign the message.
The claims say that this win is no more likely than that of Block/Refused, over ideal preprocessing and on the lattice engine, counted from
round 1 and from round 4. They rest on the same test: the resource names no session on a committee with T corrupt parties or more. On the
engine this test refuses nothing under Members.Ok (Refused.Blind). -/
noncomputable section
namespace Block.Plain
open Common Common.Threshold Moulin Classical
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit toLattices toForgery)
open Block.Joined (Params Members Attacker Job rest rules admitted after layout isOracle reduce)

/-- Each request on the message in which a party took part, as `did` says, has an honest signer that did not. -/
def Unsigned [Kit] {S : Scheme τ Oracle Oracle.Answer} (w : Log S) (did : ℕ → Request τ → Prop) (msg : Bytes) : Prop :=
  ∀ r : Request τ, r.msg = msg → (∃ c, did c r) → ∃ c ∈ r.signers, ¬ w.Corrupt c ∧ ¬ did c r
/-- A valid signature under a key that an honest party generated, on a message that meets `P`. -/
def won [Kit] (S : Scheme τ Oracle Oracle.Answer) (P : Log S → Bytes → Prop) : Goal S (Forgery τ) := fun f g => do
  pure ((← S.verify g.log.pub f.origin.key f.msg f.sig) ∧ g.log.Born f.origin ∧ P g.log f.msg)
/-- A party takes part by the message at which it notes its release. In `late` the parties must have done so for one mark. -/
def early [Kit] (S : Scheme τ Oracle Oracle.Answer) := won S fun w => Unsigned w w.Answered
def late [Kit] (S : Scheme τ Oracle Oracle.Answer) := won S fun w msg => ∀ y, Unsigned w (w.Released y) msg
/-- **In each run, each committee on the line of a key that was born has fewer than `T` corrupt parties.** -/
def Lined : Prop := ∀ [Kit] Q C (α : Type) (A : Adversary (scheme Q) α), Leaves (fun r => ∀ s h₀ h, r.2.log.Born h₀ →
  (model Q).Line r.2.log s h₀ h → Fit (· ∈ C) h.com) ((model Q).play C A)
/-- **Over ideal preprocessing.** -/
def Covered : Prop := ∀ [Kit] Q C A, (model Q).adv (.random Oracle.law) C (early _) A ≤ Refused.forgery Q C A
section
variable [Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps) (n : ℕ) (A : Attacker Q Z C R)
/-- The chance of this win in the game of Block.Joined, and in that of Block.Late.Joined. -/
def joined : ℝ := (((rest Q Z C R).afterWith layout fun f w => (decide ·) <$> early _ f w.1).real (rules n)).chance (admitted A)
def joinedLate : ℝ := (MoulinBlock.Engine.After.real { Late.Joined.later Q (after Q Z C R).answer with
  last := fun f w => (decide ·) <$> late _ f w.1.1 } (rules n)).chance (admitted A)
end
/-- **On the engine.** -/
def OnEngine : Prop := ∀ [Params] (Z : Members) C R Q n (A : Attacker Q Z C R),
  joined Q n A ≤ Joined.Refused.forgery Q n A ∧ joinedLate Q n A ≤ Late.Joined.Refused.forgery Q n A
/-- The bound of Sizes.Whole for this win. -/
def Whole [Params] (κ e : ℝ) : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M (r m : ℝ), Z.Ok C →
  Z.n ≤ 2 ^ 29 → n ≤ 2 ^ 64 → Q.resharings ≤ 2 ^ 22 → Q.blocks ≤ 2 ^ 52 → Q.attempts ≤ 2 ^ 60 → Q.names = 1 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + M ≤ 2 ^ 200 → 0 ≤ r → 0 ≤ m →
  Sizes.Hard (Joined.Refused.drawn Q false Z C R) (rules n) (admitted A) r m → let B := reduction Q C (reduce Q n A)
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 300],
    joined Q n A ≤ κ * Y ^ e + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.04 / 2 ^ 66
/-- **The whole bound**, at both parameter sets. -/
def Priced : Prop := @Whole .small 1.062 0.9991 ∧ @Whole .large 1.092 0.999
end Block.Plain
