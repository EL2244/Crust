import Block.Requests.Joined.Statement
import Block.Sizes.Statement
/-! # Requests that list attempts: the win that reads no command to reshare, and the whole bound

The win of `Block/Plain`, in the game of `Block/Requests/Joined`. A signature counts if it is valid under a key that an honest party generated, and each request
on its message in which an honest party took part has an honest signer that did not. All limits of these two files stay. -/
noncomputable section
namespace Block.Listed.Plain
open Common Common.Threshold Moulin Classical Block.Requests
open MoulinTracked.Signer (Kit toLattices toForgery)
open Block.Joined (Params Members rules layout)

def won [Kit] (S : Scheme τ' IdealSigner.Oracle IdealSigner.Oracle.Answer) : Goal S (Forgery τ') := fun f g => do
  pure ((← S.verify g.log.pub f.origin.key f.msg f.sig) ∧ g.log.Born f.origin ∧ ∀ r : Request τ', r.msg = f.msg → (∃ c, g.log.Answered c r) →
    ∃ c ∈ r.signers, ¬ g.log.Corrupt c ∧ ¬ g.log.Answered c r)
/-- The chance of this win on the engine. -/
def joined [Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps) (n : ℕ) (A : Attacker Q Z C R) : ℝ :=
  (MoulinBlock.Engine.After.real { after Q Z C R with last := fun f w => (decide ·) <$> won _ f w.1.1 } (rules n)).chance (admitted A)
/-- **This win is no more likely than that of the bounds**, over ideal preprocessing and on the engine. -/
def Covered : Prop := (∀ [Kit] Q C A, (model' Q).adv (.random IdealSigner.Oracle.law) C (won _) A ≤ forgery' Q C A) ∧
  ∀ [Params] (Z : Members) C R Q n (A : Attacker Q Z C R), joined Q n A ≤ forgery Q n A
/-- The bound of `Sizes.Whole`, up to `2^190` calls and moves. -/
def Whole [Params] (κ e : ℝ) : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M (r m : ℝ), Z.Ok C →
  Z.n ≤ 2 ^ 29 → n ≤ 2 ^ 64 → Q.resharings ≤ 2 ^ 22 → Q.blocks ≤ 2 ^ 52 → Q.attempts ≤ 2 ^ 60 → Q.names = 1 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + M ≤ 2 ^ 190 → 0 ≤ r → 0 ≤ m →
  Sizes.Hard (drawn Q false Z C R) (rules n) (admitted A) r m → let B := reduction Q C (unlist C (reduce Q n A))
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 300],
    joined Q n A ≤ κ * Y ^ e + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.04 / 2 ^ 66
/-- **The whole bound**, at both parameter sets. -/
def Priced : Prop := @Whole .small 1.062 0.9991 ∧ @Whole .large 1.092 0.999
end Block.Listed.Plain
