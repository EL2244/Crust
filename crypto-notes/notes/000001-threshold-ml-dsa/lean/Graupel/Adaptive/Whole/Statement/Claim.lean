import Graupel.Adaptive.Whole.Statement.Front
import Graupel.Adaptive.Whole.Statement.Imitate
import Graupel.Adaptive.Whole.Statement.Rows
/-! # Graupel with a dealer: unforgeability under adaptive corruption with no erasure

A trusted dealer makes the key. The adversary corrupts up to T - 1 parties at any time, and each corruption shows all
states that the party ever had (Adaptive.Game). The claims are in the random oracle model, with the PRF as one more
random oracle on its key and input, and for classical adversaries alone. The bound is that of the static claims, with two
changes. The term on the PRF becomes n / 2^256, which pays for a call of the PRF at the key of a pair of honest parties
and for a call of the gate's oracle at a hidden key. The count n has larger terms in the number of messages. The other
small terms (two messages with one μ, guessed openers and pieces of coins, repeated strings) lie in the term n / 2^255
inside the power. The caps of 2^64 blocks and 2^60 attempts, the premise E.Correct ε, the model of the parties' builds and
the floor ε + 2^(-136.6) are those of the static claims. An evaluator that passes no block meets the premise, so no rate of
signing follows. Costs says what the reductions ask of their problems, and which work of theirs no claim counts.

The static caveats on the count at a release hold here too (Statement.Release.Claim). A released attempt need not give a
signature, a coordinator alone can cause such a release, and honest signers are not told the bit.

With all advantages at zero, ε = 2^(-130.91) and 2^64 moves, the bound is 2^(-125.3) at 2^128 oracle calls, where the
static bound is 2^(-125.8) with no term on the PRF and Theorem A of proofs/adaptive-graupel.md has 2^(-126.3). At 2^84 oracle calls it is
2^(-130.8) (all computed; Witness.BoundSpec has proved figures).

The claims do not cover quantum adversaries, a PRF that is no random oracle, key generation, resharing, signing by tokens
or in turns, and the strong and one-more forms. Commands to reshare, which the parties refuse, can make the key count as
lost, and then no forgery counts (Adaptive.Game). Adaptive/Refused has the bounds without this loss. The oracle for the
PRF returns values of the needed type, and no tie to the code or to KMAC reaches this game. Theorem A covers
two more things that are not stated here: a dealer whose output is altered, and the count at a release with v and b read
in the clear. The claims end at key-only forgery with all of t shown, and Corollaries takes them to MLWE and
SelfTargetMSIS.

A reader may take the layers from the adversary down. toCollision and front are in Front, the rules on single attempts
in Requests, imitate in Imitate, toSign in Sums, and the ideal signer with its solvers in Signer and Rows. Solvers
composes each reduction into one layer. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Common.Threshold Graupel.Falls
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (A : Adversary F T N)

/-- The adversary against the game in which one ideal signer answers for all honest parties. -/
def central : Signer.Caller := (Sums.toSign E T).run ((Wide.imitate F T N).run ((front F T N).run A))
/-- The chance that the reduction finds a collision of the hash. -/
def advCollision : ℝ := collision F ((Falls.toCollision F T N).run A ())
/-- A makes at most qH oracle calls, those of the PRF among them, and at most M other moves. -/
def Bounded (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M
/-- The count n that the bound's terms on oracle calls read. It is a figure of the proof. -/
def calls (qH M : ℕ) : ℝ := 2 * qH + 2 ^ 32 * M + 2 ^ 68
/-- The bound for the count that rel chooses, with the static factor on key-only forgery. -/
def limit (rel : Bool) (ε : ℝ) (qH M : ℕ) : ℝ :=
  bound (calls qH M) ε (advCollision F T N A + calls qH M / 2 ^ 256) (Signer.machinery rel (central F T N A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * Signer.advForgery rel (central F T N A))
/-- One statement for all evaluators, committees and adversaries that meet the premises. -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ), Adversary F T N → ℝ → ℕ → ℕ → Prop) : Prop :=
  ∀ E F T N A ε qH M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M → p E F T N A ε qH M
/-- A forgery counts on a message that is not opened: no request for it was opened on one view by all its signers that
are never corrupted. -/
def Unforgeable : Prop := Always fun _ F T N A ε qH M => forge F T N .opened A ≤ limit F T N A false ε qH M
/-- A forgery counts unless these signers sent their last message on the same inputs, for at least one attempt. The terms
are those of the count at a release. -/
def UnforgeableAtLastMessage : Prop := Always fun _ F T N A ε qH M => forge F T N .answered A ≤ limit F T N A true ε qH M
/-- A forgery counts unless they did so on the same pad inputs, with the true value and an accepting bit. -/
def UnforgeableAtRelease : Prop := Always fun _ F T N A ε qH M => forgeUnreleased F T N A ≤ limit F T N A true ε qH M
end Graupel.Adaptive
