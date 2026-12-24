import MoulinUnaided.Statement.ReleasedJoined
import MoulinUnaided.Statement.ReleasedWire
import MoulinUnaided.Refused.Late.Statement
import MoulinUnaided.Refused.Engine.Last
/-! # Unaided Moulin at the release, on real messages and on the engine, for the win that commands to reshare do not void

The claims of MoulinUnaided/ReleasedJoin, for the win in which a forgery counts under each key that an honest party generated,
whatever commands were given (see MoulinUnaided/Refused/Statement). Each definition is that of the file
Statement/ReleasedWire or ReleasedJoined
with the same name, with the goal of Model.bearing in place of the goal of the model. The games on the engine end with
the last step of Refused/Engine/Last. Their moves and answers are the same. The solvers for ML-DSA-65's problems are the
same. The other solvers run the same code, and judge the run by the larger win where they read it.

For the forms without the engine the guard is the ideal preprocessing.
The resource refuses each session on a committee with T corrupt parties or more, key generations and batches among them
(Prep.name). No real party can make this
test, since it reads the corrupt set. It stands for a premise on the deployment: no honest holder deals toward such a
committee, and no honest party runs another session on one, as with a list of fit committees that is fixed ahead
(Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. The resource also deals nothing to
corrupt receivers, which is sound only below T of them, so no run of these games is a true move to such a
committee. In the protocol a true
move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the move
with the key. A holding of the line with T corrupt parties still excuses each message (Bearing). By reading, the same test
keeps the line fit, which no claim states.

For the forms on the engine the guard is another one.
The engine runs sessions only on the committees of a list that is fixed before the game, each with fewer than T corrupt
parties (Members.Ok). This list is the guard. It is a premise on the deployment, which parties can keep but cannot check
for fitness, and which the specification does not make. Under it the test of the ideal preprocessing on the corrupt set,
which stands at the hand-over after the final check, refuses no task for its corrupt parties (Refused/Solvers, Blind). No game plays
a move off the list. In the protocol a true move to a committee with T corrupt parties or more hands over the key, and
this win counts the forgery, unless an honest new party ends the move with the key. A holding of the line with T corrupt
parties still excuses each message (Bearing). By reading, the list keeps the line fit, which no claim states. No control
shows that the list is needed, and no witness here reshares.

Only the claims below are restated. The steps that the proofs pass through are stated here and have no top. The claims
Stronger and the witnesses read the original win and have no twin here. The form on real messages has no premise Members.Ok.
The ties to code, secrecy, robustness and blame keep the loss by commands unless another folder Refused restates them.
The counts of calls, the sizes of the added terms and the witnesses are not restated. The last claim compares the chances
with the original ones. No witness shows that a new chance is strictly larger. The comments of the definitions are the original ones. A name in
them means the definition here or in Refused/Solvers where there is one, and else the original one. The last step of rest is not read. -/
noncomputable section
section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Moulin Classical
open IdealSigner (Oracle)
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)
namespace Refused
/-- The game after the final check. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).afterWith layout (last Q Z C R)
/-- The chance of a forgery on a message that is not released, against the joined protocol. -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).real (rules n)).chance A
/-- The game after the final check with the written draw of `Joined`. The engine's solvers run this form. -/
abbrev drawn (Z : Members) (C : Finset ℕ) (R : ℕ) := Engine.Draw.afterWith (K := rest Q Z C R) layout (last Q Z C R) (draw Q Z C R)
/-- The bound, if `x` bounds the chance in the game of `Released`. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := (drawn Q Z C R).trapdoorTerms (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((drawn Q Z C R).hidingTerms (rules n) A + x)
/-- **The functionality shows no more than the scheme's preprocessing**, also with late approval. `Z.Ok C` says that each committee
is empty, or has a valid size and fewer than `T` parties in `C`. -/
def Translates : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B, Z.Ok C →
  (after Q Z C R).ideal.chance B ≤ Released.Refused.forgery Q C (translate Q B)
/-- **A forger against the joined protocol is a forger against the scheme with late approval**, but for the engine's terms. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (Released.Refused.forgery Q C (reduce Q n A))
open IdealSigner.Released (late toLattices toForgery) in
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS at the parameters of ML-DSA-65**, and also to a key-only forger
with `t` in full or a finder of the key. Both endings pay the ideal signer's loss and the factor of late approval. The adversary makes `k`
calls of the oracles and `M` other moves. With `Q.names = 1` a check of the core names one value, as the scheme's does. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 558 * M ≤ 2 ^ 256 →
  let B := Released.reduction Q C (reduce Q n A); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgery Q n A ≤ total Q n A (bound (late (toLattices Q.signer B)) + Q.extra k M) ∧
  forgery Q n A ≤ total Q n A (bound (late (toForgery Q.signer B + hashed k M / 2 ^ 512)) + Q.extra k M)
/-- The engine's LWE advantages in `total`, which are its two sums without their constant terms. -/
def learnings (n : ℕ) (A : Attacker Q Z C R) : ℝ := (drawn Q Z C R).trapdoorTerms (rules n) A - Z.n / 2 ^ 294 +
  Engine.factor n * ((drawn Q Z C R).hidingTerms (rules n) A - n * 2 ^ (-135 : ℝ))
open IdealSigner.Released (toLattices toForgery) in
/-- **In numbers**, at the order `2^12`, `2^22` resharings, `2^55` batches, `2^60` attempts, `2^62 + 2^55` runs of single parties, `2^40`
memberships and `2^180` calls and moves, for both endings. At `Y = 2^-128` the first term is `2^-126.3`, and at `2^180` calls the estimates put it at `2^-4.4` in gates and above 1 in core-SVP. It reaches `2^-68`, most of which is
the engine's soundness error, at `Y = 2^-69.5`, so the 1.35 bits of late approval show only above that. `learnings` holds about `2^92`
advantages at `2^29` honest memberships and `2^103` at `2^40`, and `Engine.factor n` is below 1.0003. As `Joined` says, the solvers as written
draw about `2^98` bits at these sizes, beside the answers of oracles. They also read about `2^120` coefficients of lists over all memberships, by the count of
code/calc/moulin/solver_draws.py. No claim counts their work. -/
def Figure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M, Z.Ok C → Q.names = 1 →
  Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → n ≤ 2 ^ 62 + 2 ^ 55 → Z.n ≤ 2 ^ 40 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + M ≤ 2 ^ 180 →
  let B := Released.reduction Q C (reduce Q n A)
  ∀ Y ∈ [toLattices Q.signer B, toForgery Q.signer B],
    forgery Q n A ≤ 2.61 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 68 + learnings Q n A
end Refused
end MoulinUnaided.Joined.Late
end

section
namespace MoulinUnaided.Released
open Common Common.Threshold Common.Channels Moulin Classical
open IdealSigner (Oracle)
variable (f : Functions) (Q : Caps) (C : Finset ℕ) (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ))
namespace Refused
/-- The chance of a forgery on real messages, on a message that is not released. -/
def wireForgery : ℝ := (wired (board Q)).adv (.random Oracle.law) C ((wired (board Q)).bearing.unreleased 4) A
/-- The real game with the streams of honest pairs left open, on which the solvers for the PRF and the hash run. -/
def leftOpen := openGame (board Q) C (onLog ((board Q).bearing.unreleased 4) (fun _ => .init, (.empty, 0), .init _)) A
/-- Two inputs of the hash with one value, from two views with one digest. -/
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- The advantages of the solvers for the PRF and for the hash of digests. -/
def wireAdvantages : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A)
/-- What real messages cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := wireAdvantages f Q C A + 1 / 2 ^ 149
/-- **A forger on real messages gives one over the board.** -/
def OnWire : Prop := ∀ f Q C A, Bounded f Q A → wireForgery f Q C A ≤ forgery Q C (overBoard f Q A) + wireCost f Q C A
open IdealSigner.Released (late toLattices toForgery) in
/-- **And so solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65**, and also a key-only forger with `t` in full or a finder
of the key. Both endings pay the ideal signer's loss and the factor of late approval. The adversary makes `n` calls of the oracles and
`M` steps and calls of the preprocessing. With `Q.names = 1` a check of the core names one value, as the scheme's does. -/
def WireSecure : Prop := ∀ f Q C A α n M, Q.names = 1 → IdealSigner.Range Q.signer α → Bounded f Q A →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → n + 2790 * M ≤ 2 ^ 256 →
  let B := reduction Q C (overBoard f Q A); let extra := Q.extra n (5 * M) + wireCost f Q C A
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer B)) + extra ∧
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512)) + extra
open IdealSigner.Released (toLattices toForgery) in
/-- **In numbers**, at the order `2^12`, `2^22` resharings, `2^55` batches, `2^60` attempts and `n + 5 M ≤ 2^180`, for both endings. The factor
2.6 is 1.02 where a message counts from round 1. At `Y = 2^-128` the first term is `2^-126.3`, and at `2^180` calls the estimates put it at `2^-4.4` in gates and above 1 in core-SVP. It reaches `2^-71` at `Y = 2^-72.5`, so the 1.35
bits of late approval show only above that. The checks take up to `2^-71.6` of this term, and nearly all the rest is slack. -/
def WireFigure : Prop := ∀ f Q C A n M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 → Bounded f Q A →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → n + 5 * M ≤ 2 ^ 180 →
  let B := reduction Q C (overBoard f Q A)
  ∀ Y ∈ [toLattices Q.signer B, toForgery Q.signer B],
    wireForgery f Q C A ≤ 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 + wireAdvantages f Q C A
end Refused
end MoulinUnaided.Released
end

namespace MoulinUnaided.Refused
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. -/
def LateJoinLarger : Prop :=
  @Released.wireForgery ≤ @Released.Refused.wireForgery ∧
  @Joined.Late.forgery ≤ @Joined.Late.Refused.forgery
end MoulinUnaided.Refused
