import Graupel.Proof.WeightsSpec
import Graupel.Statement.Game
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
/-! # Graupel: the one-more game

The adversary wins with more distinct valid signatures on one message than there are answered attempts on it. An attempt
is answered once all honest signers of its request have sent their last message for it on the same inputs. It counts
whether or not it passed the rejection test, the coordinator reported true values, or its response kept the limit of 55
hints. The count is of attempts and not of requests, and the last round answers all live attempts of a request at once.
So one approved request excuses up to 56 signatures, also when the coordinator reports false values and no signature
comes out. Signatures that differ in the hints alone are distinct. A signature is a decoded triple, and the encoding of
FIPS 204 gives each accepted triple one string (Fips204.Main.canonical). -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The number of answered attempts on the message, each named by its batch and number. An attempt counts also if unequal builds gave different pad inputs. The set is written by its
defining property, and a program reads it off the log. -/
def answered (w : Log (scheme F T N)) (h : Threshold.Holding types) (msg : Bytes) : ℕ :=
  Set.ncard {x : Digest × Attempt | ∃ y r I, r.share = h ∧ r.msg = msg ∧ r.aux = .inr (x.1, I) ∧ (y.2.2 x.2).isSome ∧
    (model F T N).Enough w h (Finished F T N w y · r) ∧
    ∀ c ∈ r.signers, (model F T N).Honest w h c → Finished F T N w y c r}
/-- The adversary names the key, a message and a list of signatures. -/
abbrev Many := Threshold.Holding types × Bytes × List Sig
/-- An adversary of the game that outputs such a list. -/
abbrev ManyAdversary := Threshold.Adversary (scheme F T N) Many
/-- The chance that A outputs one signature more than the answered attempts, with the parties of C corrupt. -/
def forgeMore (C : Finset Party) (A : ManyAdversary F T N) : ℝ :=
  (model F T N).adv (.random Oracle.dist) C ((model F T N).oneMore (answered F T N)) A
/-- The chance that a uniform answer of the hash gives a good challenge. -/
def filterRate : ℝ := (chance (unif Out) fun o => GoodChallenge (sampleInBall o)).toReal
end Graupel
