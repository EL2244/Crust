import Block.Late.Statement.Joined
import Common.Threshold.Refused.Statement.Bearing
/-! # Blocks with late approval, for the win that commands to reshare do not void

The claims of Block/Late at key sets 5 and 6, over ideal preprocessing and on the lattice engine, for the win in which a forgery counts
under each key that an honest party generated, whatever commands were given. Each definition is that of Late/Statement/Sets or
Late/Statement/Joined with the same name, with the goal of Model.bearing in place of the goal of the model. Moves, answers, reductions and
the solvers for ML-DSA-65's problems are the same. The engine's solvers run the same code and judge the run by the larger win.

The guards are those of Refused/Statement and Refused/Joined/Statement. Over ideal preprocessing the resource refuses each session on a
committee with T corrupt parties or more. On the engine, sessions run only on a list of committees that is fixed before the game, each with
fewer than T corrupt parties (Members.Ok). Both stand for a premise on the deployment that no party can check. -/
noncomputable section
namespace Block.Late.Refused
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit Loss bound)
open Block.Joined (Params kit)
open BlockSigner (Form)

/-- The chance of a forgery on a message that is not released, where no command makes the key count as lost. -/
def forgery [Kit] (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  (model Q).adv (.random IdealSigner.Oracle.law) C ((model Q).bearing.unreleased 4) A
/-- **A forger against the scheme wins against the ideal signer** in the game that counts released responses. -/
def Online : Prop := ∀ [Kit] Q C A, Q.names = 1 → forgery Q C A ≤ (signerGame Q.signer .message).chance (reduction Q C A) + Q.checks
variable (d : Digit)
/-- **A forger on a message that is not released** gives these solvers, when the drawn blocks hold at most `N` attempts in all, made or not, and at
most `2^60` attempts are requested. The term `hashed n M / 2^512` pays for a message whose `μ` equals `H(pk)`. -/
def Secure (N : ℕ) (l : Loss) : Prop := letI := d.params
  ∀ Q C A α n M, 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Within Q A α n M →
  forgery Q C A ≤ bound l Q.resharings α (Form.late.price d.keySet (lattices d Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ bound l Q.resharings α (Form.late.price d.keySet (forgers d Q C A + hashed n M / 2 ^ 512)) + Q.extra n M
/-- **The four rows.** -/
def Lines : Prop := (Secure .five (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ Secure .five (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  Secure .six (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ Secure .six (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- At `2^22` resharings, `2^180` calls and moves and the order `2^12`: a factor `k`, a power `p`, the floor `1.05 * 2^-E` of the ideal signer and the terms
of `Block.Small`. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := letI := d.params
  ∀ Q C A n M, Q.resharings ≤ 2 ^ 22 → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Within Q A 4096 n M → n + M ≤ 2 ^ 180 →
  ∀ Y ∈ [lattices d Q C A, forgers d Q C A], 0 ≤ Y + 1 / 2 ^ 198 ∧ forgery Q C A ≤ k * (Y + 1 / 2 ^ 198) ^ p + 1.05 / 2 ^ E + Q.extra n M
/-- **In numbers.** The factors are those of `Block.Figure` times 2.552 and 2.208. -/
def Figure : Prop := (InNumbers .five (2 ^ 60) 2.71 0.9991 130 ∧ InNumbers .five (2 ^ 64) 3.17 0.9982 131) ∧
  InNumbers .six (2 ^ 60) 2.41 0.999 128 ∧ InNumbers .six (2 ^ 64) 3.03 0.9976 130
end Block.Late.Refused

namespace Block.Late.Joined.Refused
open Common Common.Threshold Moulin Classical
open MoulinBlock.Engine (After simulator soundnessError factor)
open MoulinTracked.Signer (Loss bound)
open BlockSigner (Form)
open Block.Joined (Params kit Members Attacker gate face rules admitted tossing isOracle after)
section
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)
/-- The game after the final check, with these answers to the scheme's moves and the goal of late approval. The calls of the functionality
get the answers `f`. -/
@[reducible] def later (f : (x : (face Q Z C R).Q) → (after Q Z C R).σ →
    Prog IdealSigner.Oracle IdealSigner.Oracle.Answer ((face Q Z C R).R x × (after Q Z C R).σ)) : After (face Q Z C R) (Forgery τ) :=
  { after Q Z C R with
    answer := fun
      | .inl x, w => (fun r => (r.1, (r.2, w.1.2), w.2)) <$> gate Q w.1.2 (answer Q) x w.1.1
      | .inr x, w => f (.inr x) w
    last a w := (decide ·) <$> (Block.model Q).bearing.unreleased 4 a w.1.1 }
/-- **The chance of a forgery on a message that is not released**, against the joined protocol. -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((later Q (after Q Z C R).answer).real (rules n)).chance (admitted A)
/-- The same game with the written draw of `Block.Joined`. -/
abbrev drawn (trusted : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) := later Q (Block.Joined.drawn Q trusted Z C R).answer
/-- The bound, if `x` bounds the chance in the game of `Scheme`. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := let K := drawn Q false Z C R
  K.trapdoorTerms (rules n) (admitted A) + soundnessError n + factor n * (K.hidingTerms (rules n) (admitted A) + x)
end
/-- **Toss 1 becomes the trusted coin**, with no loss. -/
def Tosses : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R),
  (drawn Q false Z C R).ideal.chance ((simulator (rules n)).run (admitted A)) ≤ (drawn Q true Z C R).ideal.chance ((tossing Q n).run (admitted A))
/-- **With a trusted coin, the functionality shows no more than the scheme's preprocessing.** -/
def Translates : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (drawn Q true Z C R).ideal.chance B ≤ Late.Refused.forgery Q C (translate Q B)
/-- **A forger against the joined protocol is a forger against the scheme with late approval**, but for the engine's terms. -/
def ToScheme : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (Late.Refused.forgery Q C (reduce Q n A))
/-- The claim for an adversary with `k` calls of the oracles and `M` other moves, when the blocks that open toss 1 hold at most `N` attempts in all
and at most `2^60` attempts are requested. -/
def Secure (d : Digit) (N : ℕ) (l : Loss) : Prop := letI := d.params
  ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 510 * M ≤ 2 ^ 256 →
  let B := reduce Q n A; let at' (Y : ℝ) := total Q n A (bound l Q.resharings α (Form.late.price d.keySet Y) + Q.extra k M)
  forgery Q n A ≤ at' (lattices d Q C B) ∧ forgery Q n A ≤ at' (forgers d Q C B + hashed k M / 2 ^ 512)
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, or to key-only forgery with `t` in
full plus key recovery**, at key sets 5 and 6. -/
def Lines : Prop := (Secure .five (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ Secure .five (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  Secure .six (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ Secure .six (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The claim at the order `2^12`, with at most `2^r` runs of single parties, `2^22` resharings and `2^180` calls and moves. The last term covers the
soundness error, the floor of `bound` and `Q.extra k M`. -/
def InNumbers (d : Digit) (N : ℕ) (κ e : ℝ) (r : ℕ) (f : ℝ) (E : ℕ) : Prop := letI := d.params
  ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M, Z.Ok C → n ≤ 2 ^ r → Q.resharings ≤ 2 ^ 22 →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + M ≤ 2 ^ 180 → let K := drawn Q false Z C R
  ∀ Y ∈ [lattices d Q C (reduce Q n A), forgers d Q C (reduce Q n A)], forgery Q n A ≤
    K.trapdoorTerms (rules n) (admitted A) + f * (K.hidingTerms (rules n) (admitted A) + κ * (Y + 1 / 2 ^ 198) ^ e) + 1 / 2 ^ E
/-- **The bound in numbers**, for the four rows of `Lines` in their order. -/
def Figure : Prop :=
  (InNumbers .five (2 ^ 60) 2.71 0.9991 60 1.0001 69 ∧ InNumbers .five (2 ^ 64) 3.17 0.9982 64 1.0012 66) ∧
  InNumbers .six (2 ^ 60) 2.41 0.999 60 1.0001 69 ∧ InNumbers .six (2 ^ 64) 3.03 0.9976 64 1.0012 66
end Block.Late.Joined.Refused

namespace Block.Refused
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. -/
def LateLarger : Prop := @Late.forgery ≤ @Late.Refused.forgery ∧ @Late.Joined.forgery ≤ @Late.Joined.Refused.forgery
end Block.Refused
