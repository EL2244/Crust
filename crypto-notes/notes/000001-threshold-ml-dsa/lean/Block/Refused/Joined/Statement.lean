import Block.Joined.Statement.Joined
import Block.Refused.Forms.Statement
import Block.Refused.Engine.Last
/-! # Blocks on the engine, for the win that commands to reshare do not void

The claims of Block/Joined, for the win in which a forgery counts under each key that an honest party generated,
whatever commands were given (see Block/Refused/Statement). Each definition is that of the file
Joined/Statement/Joined
with the same name, with the goal of Model.bearing in place of the goal of the model. The games on the engine end with
the last step of Refused/Engine/Last. Their moves and answers are the same. The solvers for ML-DSA-65's problems are the
same. The other solvers run the same code, and judge the run by the larger win where they read it.

The engine runs sessions only on the committees of a list that is fixed before the game, each with fewer than T corrupt
parties (Members.Ok). This list is the guard. It is a premise on the deployment, which parties can keep but cannot check
for fitness, and which the specification does not make. Under it the test of the ideal preprocessing on the corrupt set,
which stands at the hand-over after the final check, refuses no task for its corrupt parties (Blind, below). No game plays
a move off the list. In the protocol a true move to a committee with T corrupt parties or more hands over the key, and
this win counts the forgery, unless an honest new party ends the move with the key. A holding of the line with T corrupt
parties still excuses each message (Bearing). By reading, the list keeps the line fit, which no claim states. No control
shows that the list is needed, and no witness here reshares.

Only the claims below are restated. The steps that the proofs pass through are stated here and have no top. ToSigner
reads the original win and has no twin here.
The ties to code, secrecy, robustness and blame keep the loss by commands unless another folder Refused restates them.
The counts of calls, the sizes of the added terms and the witnesses are not restated. JoinedLarger compares the chances
with the original ones. No witness shows that a new chance is strictly larger. The comments of the definitions are the original ones. A name in
them means the definition here where there is one, and else the original one. The last step of rest is not read. -/
noncomputable section
section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs Tossed Rest Draw Rules Digest Consistent honest simulator soundnessError factor)
open MoulinTracked.Signer (Loss bound toLattices toForgery lines18)
open Block.Joined.Layout (opened coinOf overwrite)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)
namespace Refused
/-- The game after the final check. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).afterWith layout (last Q Z C R)
/-- **The chance of a forgery against the joined protocol.** -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).real (rules n)).chance (admitted A)
/-- The game after the final check with this program. The engine's solvers run the form in which a block brings its own coin. -/
abbrev drawn (trusted : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) := (draw Q trusted Z C R).afterWith layout (last Q Z C R)
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := let K := drawn Q false Z C R
  K.trapdoorTerms (rules n) (admitted A) + soundnessError n + factor n * (K.hidingTerms (rules n) (admitted A) + x)
/-- **Toss 1 becomes the trusted coin**, with no loss. -/
def Tosses : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R),
  (drawn Q false Z C R).ideal.chance ((simulator (rules n)).run (admitted A)) ≤
    (drawn Q true Z C R).ideal.chance ((tossing Q n).run (admitted A))
/-- **With a trusted coin, the functionality shows no more than the scheme's preprocessing.** -/
def Translates : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (drawn Q true Z C R).ideal.chance B ≤ Block.Refused.forgery Q C (translate Q B)
/-- **A forger against the joined protocol is a forger against the scheme**, but for the engine's terms. -/
def ToScheme : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (Block.Refused.forgery Q C (reduce Q n A))
/-- The claim for an adversary with `k` calls of the oracles and `M` other moves, when the blocks that open toss 1 hold at most `N`
attempts in all and at most `2^60` attempts are requested. Here `l` is the loss of the nonce's rejection theorem at its order `a`, `α` is
the order that pays for share conversion, and `bound` raises the advantage to the power `(1 - 1/a) (1 - 1/α)`. The premises on `Q.names`
(a check names one value) and on `k + 510 M` are those of `Block.Within`. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 510 * M ≤ 2 ^ 256 → let B := reduction Q C (reduce Q n A)
  forgery Q n A ≤ total Q n A (bound l Q.resharings α (toLattices Q.signer B) + Q.extra k M) ∧
  forgery Q n A ≤ total Q n A (bound l Q.resharings α (toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, or to key-only forgery with `t` in
full plus key recovery**, at each of the two sets as the only set under the key. The rows at `2^60` and `2^64` attempts allow `2^52.1` and `2^56.1` blocks,
where `proofs/block-sessions.md` has rows at `2^52` and `2^56`. -/
def Lines : Prop := (@Secure .small (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure .small (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure .large (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure .large (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The claim at the order `2^12`, with at most `2^r` runs of single parties, `2^22` resharings and `2^180` calls and moves. The advantage at
ML-DSA-65 takes a factor `κ` and a power `e`, and `2^-300` covers `hashed k M / 2^512`. The last term covers the soundness error, the floor
of `bound` and `Q.extra k M`. -/
def InNumbers (N : ℕ) (κ e : ℝ) (r : ℕ) (f : ℝ) (d : ℕ) : Prop :=
  ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M, Z.Ok C → n ≤ 2 ^ r → Q.resharings ≤ 2 ^ 22 →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + M ≤ 2 ^ 180 → let K := drawn Q false Z C R; let B := reduction Q C (reduce Q n A)
  let sum (x : ℝ) := K.trapdoorTerms (rules n) (admitted A) + f * (K.hidingTerms (rules n) (admitted A) + κ * x ^ e) + 1 / 2 ^ d
  forgery Q n A ≤ sum (toLattices Q.signer B + 1 / 2 ^ 4000) ∧ forgery Q n A ≤ sum (toForgery Q.signer B + 1 / 2 ^ 300)
/-- **The bound in numbers**, for the four rows of `Lines` in their order. The rows at `2^60` attempts take the first row of `Small`, and
those at `2^64` the second. -/
def Figure : Prop :=
  (@InNumbers .small (2 ^ 60) 1.06 0.9991 60 1.0001 69 ∧ @InNumbers .small (2 ^ 64) 1.24 0.9982 64 1.0012 66) ∧
  @InNumbers .large (2 ^ 60) 1.09 0.999 60 1.0001 69 ∧ @InNumbers .large (2 ^ 64) 1.37 0.9976 64 1.0012 66
end Refused
end Block.Joined
end

namespace Block.Refused
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. -/
def JoinedLarger : Prop :=
  @Joined.forgery ≤ @Joined.Refused.forgery
end Block.Refused

namespace Block.Refused
open Classical Joined in
/-- **Under the fixed list the test does not read the corrupt set.** -/
def Blind : Prop := ∀ [Params] (Z : Members) (C : Finset ℕ) (R : ℕ) (Q : Caps) (b : Prep) sid key k (t : Job Z C R) N, Z.Ok C →
  b.name Q (· ∈ C) sid (taskOf key k t) N = b.name Q (fun _ => False) sid (taskOf key k t) N
end Block.Refused
