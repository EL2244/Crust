import Graupel.Statement.Release.Layers
import Graupel.Turns.Whole.Statement.Opening.Claim
import Graupel.Turns.Whole.Statement.Pass.Game
/-! # Graupel with tokens and by turns: unforgeability counted at a pass

A message counts as signed only once each honest party of one signer set has approved it on one batch and one attempt on
it has passed: all honest members of the crew have sent their locks on the same view, openers and values and on one input
of the lock's pad, with the true value (v' = v) and an accepting bit (b = 1). Here v and b are read from ciphertexts, and Pass/Clear reads them in the clear at
one more ε. The count is later than those at approval and
at the locks, so a forgery also counts after a rejected attempt and after a false report of the coordinator, unless
another attempt on the message passed.

The premises, the caps, the form of the bound, the floor ε + 2 ^ (-131.8) and the limits are those of
Graupel/Turns/Whole/Statement/Claim. So the PRF under the pairs' keys takes the size of a token and the guard on z as inputs, and
OneSize and OnStreams in Pass/Costs give the price of the step to a PRF without them. The figures of Whole/Statement/Claim carry over to the count on
ciphertexts. With v and b in the clear the floor is 2 ε + 2 ^ (-131.8). At ε = 2 ^ (-130.91),
the figure for alike builds that run the circuit, 2 ^ (-130.26) with no approvers then becomes 2 ^ (-129.55), and
2 ^ (-127.7) with approvers becomes 2 ^ (-127.57). Builds that take one of two products have ε = 2 ^ (-130.9) (Mixed in Graupel/Witness/Builds/RoundingSpec), which
adds 0.01 to these two exponents at most. The figures for the bounds are computed, with no claim.

The reductions are those of the count at the opening, with three changes. The forger is that of the count at Graupel's last
message, with its factor 2 ^ 1.21 (Graupel/Statement/LastMessage/Spare). The reduction to the PRF keeps the game's record
and returns the verdict of the goal clean. Each lattice reduction lists the messages whose lock opened, and its last step
reads that list in place of the list of all opened messages. Graupel's count at a true release has a fourth change, for
builds that give different inputs to the pad. It is not needed here, since the layer toHanded asks below for the lock only
once all honest members have sent on one input (Layers/Imitate).

An attempt that passed need not give a signature. Round R4 comes later, the coordinator may return no sums, and the tests
on the norm of z and on the hints may fail. No party checks the sum of the bodies, so a coordinator alone can make an
attempt pass on a challenge that gives no valid signature (read from the protocol). The message counts as signed in each
case. An evaluator that passes no block meets the premise, so no rate of signing follows.

Not covered: form 0 (see Graupel/Turns/Crew/Statement/Pass), a count at the release of a share of z, quantum calls against approvals, seeded dealers (see Pass/Seeded), tampered
dealers, devices whose approval keys leak, the strong and one-more forms, key generation
and resharing. No claim ties the bounds to code. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Sign.Tokens (flag)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-! ## The reductions -/
/-- The reduction to the PRF under the pairs' keys. It holds the shares of all parties, keeps the game's record and
returns the verdict of the goal clean. -/
def toPairPrf : Layer (Given E) (Moves F Z) (Forgery types) Unit PairCall.Ans Bool :=
  Release.recorded (Whole.toPairPrf F Z C (barred F Z (α := Unit))) [] (fun x s r l => entries F Z s.1 x r.1 ++ l)
    fun f s l => (fun b => decide b) <$> (clean F Z l f s.1).via fun z => call (Sum.inr z)
/-- The reduction to ring-LWE under the opening key. It is that of the count at the opening, and its last step reads the
list of messages whose lock opened. -/
def toOpening := Release.noted Sign.Tokens.Listed.toOpening id id
/-- The reduction to circular security, changed in the same way. -/
def toCircular := Release.noted Sign.Tokens.Listed.toCircular id id
/-- The reduction to the generator. -/
def toBlocks (C : Sign.Caps) (E : Two.Sign.Engine) := Release.noted (Sign.Tokens.Listed.toBlocks C E) id id
/-- The layer over the lock's game. -/
def toLock (C : Sign.Caps) (E : Two.Sign.Engine) := Release.noted (Sign.Tokens.Listed.toLock C E) id id
section
variable (A : Adversary F Z (Forgery types))
/-- The advantage against ring-LWE under the opening key. -/
def advOpening : ℝ := advantage openingLwe (toOpening.run (Opening.carried F Z C A flag) ())
/-- The advantage against circular security. -/
def advCircular : ℝ := advantage circular (toCircular.run (Opening.carried F Z C A flag) ())
/-- The advantage against the generator. -/
def advGenerator : ℝ := advantage generator ((toBlocks caps engine).run (Opening.tableless F Z C A flag) ())
/-- The sum of the five advantages against the lock's module-LWE, one for each lock secret. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
  ((toLock caps engine).run (Opening.freshBlocks F Z C A flag)) ())
/-- The terms on the lattice problems of the evaluation and the lock, and the price of guesses at tokens. -/
def machinery : ℝ := advOpening F Z C A + advCircular F Z C A + advGenerator F Z C A + advLock F Z C A + 2 ^ (-131.9 : ℝ)
/-- Key-only forgery against the stock verifier of ML-DSA-65, by the forger of the count at Graupel's last message. -/
def advForgery : ℝ := World.rom.nma65 true ((LastMessage.toForger caps engine).run (Opening.freshBlocks F Z C A none))
/-- The terms on the PRF under the pairs' keys and on the hash. -/
def outer : ℝ := advantage (pairPrf F) ((toPairPrf F Z C).run A ()) + advCollision F Z C A
end

/-! ## The claims -/
/-- A forger wins only if a member went on without the approval of an honest approver, or within the bound. -/
def UnlessBarred : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z A qH M →
  chance F Z (goal F Z) C A ≤ Whole.chance F Z (barred F Z) C A +
    tokensBound (calls qH M) ε (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. No claim bounds
the first term for a quantum adversary, so this is a bound on forgery only if no approver is allowed (MembersAlone). -/
def QuantumUnlessBarred : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε →
  E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F Z (Forgery types) := B.shadow
  chance F Z (goal F Z) C A ≤ Whole.chance F Z (barred F Z) C A + quantumTokensBound (d * q + calls (q + h) M) ε
    (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
/-- With no approvers both bounds hold with no further term. -/
def MembersAlone : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Z.approvers = false →
  (∀ (A : Adversary F Z (Forgery types)) qH M, Bounded F Z A qH M → chance F Z (goal F Z) C A ≤
    tokensBound (calls qH M) ε (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)) ∧
  ∀ (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) q d h M,
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A : Adversary F Z (Forgery types) := B.shadow
    chance F Z (goal F Z) C A ≤ quantumTokensBound (d * q + calls (q + h) M) ε
      (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
/-- Unforgeability at a pass, with approvers. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z A qH M →
  chance F Z (goal F Z) C A ≤ tokensBound (calls qH M) ε
    (outer F Z C A + advPairPrf F Z C (barred F Z) A + advApprovalPrf F Z C (barred F Z) A + search qH M)
    (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
end Graupel.Turns.Whole.Pass
