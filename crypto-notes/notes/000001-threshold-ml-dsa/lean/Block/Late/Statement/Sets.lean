import Block.Late.Statement.Scheme
import Block.Joined.Statement.Outputs
import Block.Signer.Statement
/-! # Late approval at key sets 5 and 6, down to ML-DSA-65's own problems

At these key sets all blocks take one parameter set, and the pick reads no rule and no file. So the kit's ideal signer with its book is the
late game of `BlockSigner` (`Tie`), whose bound is the late form of Theorem A′. The solvers are those of that game, run around the reduction. Late
approval multiplies their advantage by `1.0001/(1 - p_max)`, at most 1.36 bits at key set 5 and 1.15 bits at key set 6, and adds `2^-198` (`Form.price`). The
adversary is classical, and the added terms `Q.extra` are those of `Block.Statement.Composed`. Both endings stop short of the standard's
own game. Key set 4 is in `Block/Sets/Late`, which has no join to the engine.

*Range and floor.* `Secure` also admits sizes at which its bound passes 1, such as `2^247` moves. At the sizes of `Figure` the floor is `Q.extra`, about `2^-71.5`, and at
`Y = 2^-128` the first term is about `2^-126`. So the factor of late approval shows only for advantages above about `2^-73`. In the rows at `2^64` the blocks
hold over 14 times the attempts that may be requested. At the cap on calls `Y` leads (`Block/Range`), and at prices in core-SVP the figure passes 1 near `2^179` calls (estimated). -/
noncomputable section
namespace Block.Late
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Loss bound)
open Joined (Params kit)
open BlockSigner (KeySet Rule Form lateGame toLattices toForgery)

/-- Key set 5 or 6. -/
inductive Digit | five | six
def Digit.keySet : Digit → KeySet | five => .five | six => .six
/-- The one parameter set of its blocks, as a row of the signing layer and as a kit. -/
def Digit.set : Digit → BlockSigner.Params | five => .second | six => .third
@[reducible] def Digit.params : Digit → Params | five => .small | six => .large
/-- A rule, which these key sets do not read. -/
def unread : Rule := ⟨0, 0, 0⟩
/-- The caps of the kit's signer, with its cap on blocks as the cap on coins. -/
def onSets (C : IdealSigner.Caps) : BlockSigner.Caps := ⟨C.resharings, C.attempts, fun _ => C.blocks⟩
variable (d : Digit)
/-- Each call of the kit's signer as one call of the signer for blocks, at the one parameter set and on the empty file. -/
def relay [Params] : (x : MoulinTracked.Signer.Call) → Prog BlockSigner.Call BlockSigner.Call.Reply x.Reply
  | .oracle z => call (BlockSigner.Call.oracle z)
  | .mask n sid => call (BlockSigner.Call.mask n sid) | .seed n => call (BlockSigner.Call.seed n)
  | .sums n => call (BlockSigner.Call.sums n) | .publish => call BlockSigner.Call.publish
  | .draw no => call (BlockSigner.Call.coin (no, d.set)) | .block no a => call (BlockSigner.Call.block (no, d.set) [] a)
  | .commit no j msg rest pub => call (BlockSigner.Call.commit (no, d.set) j msg rest pub)
  | .test no j c => call (BlockSigner.Call.test (no, d.set) j c) | .release no j => call (BlockSigner.Call.release (no, d.set) j)
/-- **Each caller of the kit's signer has the same chance** when its calls are passed on to the late game. -/
def Tie : Prop := ∀ (d : Digit) C new, letI := d.params
  ∀ A, (signerGame C new).chance A = (lateGame d.keySet unread (onSets C) new).chance fun i => (A i).via (relay d)

section
variable [Params] (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
/-- The caller of the signer for blocks that all steps make of `A`. -/
def caller : BlockSigner.Adversary := fun i => (reduction Q C A i).via (relay d)
/-- MLWE plus SelfTargetMSIS, and key-only forgery with `t` in full plus key recovery, for the solvers around this caller. -/
def lattices : ℝ := toLattices .late d.keySet unread (onSets Q.signer) (caller d Q C A)
def forgers : ℝ := toForgery .late d.keySet unread (onSets Q.signer) (caller d Q C A)
/-- An order up to `2^16`, and the adversary's `n` calls of the oracles and `M` other moves. -/
def Within (α : ℝ) (n M : ℕ) : Prop := Q.names = 1 ∧ 1 < α ∧ α ≤ 2 ^ 16 ∧
  (∀ i, Law.Calls Move.isOracle (A i) n) ∧ Sends Move.isOracle A M ∧ n + 510 * M ≤ 2 ^ 256
end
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
end Block.Late
