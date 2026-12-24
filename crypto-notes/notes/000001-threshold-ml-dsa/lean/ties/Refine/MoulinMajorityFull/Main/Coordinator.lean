import Refine.MoulinMajorityFull.Main.Levels
import Refine.MoulinMajorityFull.Proof.CoordinatorClaims
import Refine.MoulinMajorityFull.Proof.LevelWitnessStop
/-! # The translated coordinator drives batches and signing as the game's does

A fixed host (Proof.CoordinatorDrive) hands the messages of the game's parties to the translated Session, ReadyBatch
and Plan, and sends what they give. Batches are plain or packed. A call that panics counts as a loss.
coordinator_claims joins two claims and their witnesses.
- steps: at any tables of the oracles, each event on the result is at most as likely as with the game's coordinator,
plus the chance of a stop, which this claim does not bound. A stop is a rare value or a collision of an oracle, at
which code and game part.
- bound: the code takes the place of the coordinator of MoulinMajority.OnBytes.combined, for the events on blame. At level 1
they are a blamed honest party, a dispute with no cheater, an unsound finding, and, with at most n - t parties corrupt
or late, too many failed sets or no further set. Level 2 adds a failure with no finding. Their chance is at most the
game's bound plus a number for the stop. They count once the coordinator has ended, and not at all if an honest party
committed in a batch under a key that was not reported.

*Premises.* Words have 64 bits, the code's test of host keys is the kit's, and the reductions mod P meet HeldLaws
(Main.CoordinatorHeld removes this last premise). The kit (committees, hosts and KEM) is fixed before the game. Each
committee has 3 ≤ t ≤ n ≤ 128, the one parameter set and at most f = ⌊(t - 1)/2⌋ corrupt parties, and ciphertexts have
1,568 bytes. Both salts of a batch are fresh and uniform, and the hash by which the code makes them from its source is
not translated. In the second claim the attacker cannot move the coordinator's links, so its channels to honest
parties are authentic. That claim reads the hashes, the PRF and ExpandA as random oracles. It takes the game's caps at
up to 2^73 messages of the attacker, among them a failure of Decaps of at most 2^-174 and equal ciphertexts with
chance at most 2^-255. The attacker makes at most 2^180 oracle calls in superposition, in depth at most 2^32, and at
most 2^180 classical calls. The bound holds two numbers that no theorem bounds: Y for the game's solvers of MLWE and
SelfTargetMSIS at each key, and Z for its solver against ML-KEM. Around a quantum attacker these solvers have the
distributions of named circuits, with quantum-accessible memory and private random oracles. They make four oracle
calls for each quantum call of the attacker, two for each classical call, and for each message at most 2^52 further
calls against the lattice problems (MoulinMajority.Algorithms.with_coordinator) and 2^47 against ML-KEM (kem_linear). As that
last solver is written, its calls grow with the square of the messages, and kem_linear counts a form that repeats no
call. Their work is not counted, and it includes draws over all pairs of parties, a search that the attacker names,
and in kem_linear a walk over 2^161 pairs and a table of 2^145 bytes at the caps. Up to 2^111 calls of Encaps and
Decaps are not counted either, and Z is the game with many keys, a factor of 2^59 from one key. The claim here runs
the solvers over the attacker's classical shadow. Solvers.Coordinator.Main reads its quantum clause at such circuits.
It also shows the bound with no lattice term (coordinator_from_kem), under the same premises on the KEM, and that is
the form to cite.

*Values.* A play has one cap on its batches, and each batch runs at most as many signing sessions as batches are left
after it. So b batches of up to 32 sessions need the cap b + 32. Below a cap of 2^20 the stop costs at most 2^-38
against quantum and 2^-72 against classical attackers. At level 2 the bound holds the term 2^-22.88 times the cap, so
it is empty from a cap of 2^22.88 on.

*The host.* It runs one plan on one key, with the sets, packing and attempts that the plan gives, and one batch and
one signing session at a time. In each round it hands over one message of each party, complaints first, in the order
of parties. After a last reply it hands over, as complaints, the one message of each signer that comes by the
deadline, whatever it holds. A late complaint is lost. It drops a batch at its first finding or failed session, so the
code's refusal of a complaint after a failed session lies outside the claims, and so does the end of a live session
whose batch has failed elsewhere. The cheaters say whether a session has
signed.

*Not counted.* The host gives up in five cases, which the cheaters can force at any time. Such a play (off) counts for
no verdict, so earlier blame and later panics go uncounted.
- They name no valid committee and report at the start.
- The dealing passes 2^24 bytes at more than 4 attempts.
- A message has 2^60 bytes or more.
- A session is asked on no attempt, or on others than the first that are left.
- They name a search for the next set that does not give the plan's own pick.

If the plan's search stops at its bound on work and gives no set, this counts as no failure, and the play goes on as
the model. The test on sizes for such a stop is met at 67 of 100.

*Left out.* Key generation and resharing at the coordinator, the events of level 0, parties that run as code in the
same play, the public calls that take a source, a signed value or threads (their inner calls stand in), the outcome
that gives the first signature alone, sets in which a party has no link, other orders of messages, the names of
errors, time and memory. The signatures that a session forms are dropped from the play and compared with those of the
model alone (CodeRefs), so no claim says that they verify. The witnesses give plays that are not off, one with a
blamed party, on stand-ins for the KEM with no security. None passes a first round. -/
open Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Level
namespace Refine.MoulinMajorityFull
/-- The two claims on the translated coordinator (steps and bound), with inputs that meet their premises and values of the
bound and the stop (met). -/
structure CoordinatorClaims : Prop where
  steps : Claims
  bound : ∀ level, ConcreteOnCoordinator level
  met : Level.PremisesMet ∧ BoundValues ∧ Level.StopCapped ∧ Level.StopPasses
/-- All of them hold. -/
theorem coordinator_claims : CoordinatorClaims := ⟨claims, concreteOnCoordinator_of codedOnCode, Level.premisesMet, boundValues, Level.stopCapped, Level.stopPasses⟩
end Refine.MoulinMajorityFull
