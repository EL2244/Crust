import Graupel.Turns.Keys.Statement.Tokens.Layers
import Graupel.Turns.Whole.Statement.Pass.Corollaries
/-! # After key generation: Graupel with tokens and by turns, the claims

These are the bounds of Graupel/Turns/Whole/Statement/Pass for a key that a dealer made and the adversary changed, and for
a key from the ideal key generation. They have the form, the caps, the floor ε + 2 ^ (-131.8) and the limits that are named
there, and the premise on the evaluator is that of the origin. After the ideal key generation the two problems on the table
have errors of width 3.2. The choice and the change count as messages. The three counts are those of Statement/Graupel,
read at the crew's locks together with the approvals of the signer set. The count in the clear costs ε once more. The
factor 2 ^ 1.21 falls on the whole term for the key, and an evaluator that passes no block meets the premise.

No claim here bounds the real protocol of key generation. The ideal origin is the variant of
IdealKeygen.Game, with the five differences from KG* of proofs/graupel-keygen.md that it lists (Γ at width 2, the split bound on the centre and the move, and no
abort at 5,735 among them). Three points bear on tokens. Random below has random functions under the keys of honest pairs, while Unforgeable pays for
the real PRF, three times with approvers. KG* takes ρ and the seed of the table from one coin, and here they are independent. And all parties get one handle before
any step.

With all advantages at zero, ε = 2 ^ (-130.91), 2 ^ 128 oracle calls and 2 ^ 64 messages, the bound is 2 ^ (-130.27) with no
approvers and 2 ^ (-127.73) with them on ciphertexts, and 2 ^ (-129.55) and 2 ^ (-127.58) in the clear, for both origins
(computed). These figures leave out the price of a real key generation. The quantum bound with no approvers is 2 ^ (-115.6) at q = 2 ^ 128 and d = 2 ^ 64 (computed).

The inputs of the PRF name the size of a token and the guard on z, and no claim here takes the step to a PRF without them
(see OneSize and OnStreams in Whole/Statement/Pass/Costs, which are for the dealt key). With changed shares a true pass need
not show to a coordinator that does not know the change, and the message counts as signed all the same.

Not covered: the protocol of key generation, resharing and several committees, both forms on one key, key files, seeds from
one coin, handles that differ or come late, keys for approvals that leak, quantum calls against approvals, the smaller factor
at the opening, one ε in the clear, a count at the release of a share of z, and seeded dealers. The strong and one-more
forms are in Keys/Strong. -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Whole (tokensBound quantumTokensBound pairPrf approvalPrf search)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) {α : Type}

/-! ## The reductions, each as one layer -/
/-- Down to Graupel's ideal signer, with the output raised if the flag is up. -/
def carried (raised : Sign.Output) := ((((((toWide F Z o C).comp (control F Z o C)).comp (toHanded F Z o C)).comp
  (toHeld E Z o C)).comp (toSign E Z o C)).comp (ownMasks o)).comp (toTokens o raised)
/-- The same, once the table is uniform, and once the blocks are fresh. -/
def tableless (raised : Sign.Output) := (carried F Z o C raised).comp (toCore o)
def freshBlocks (raised : Sign.Output) := (tableless F Z o C raised).comp (toInner o)
/-- The solvers of ring-LWE under the opening key, of circular security, of the generator and of the lock's module-LWE for
the secret number m, and the key-only forger against ML-DSA-65. -/
def opening := (carried F Z o C flag).comp (toOpening o)
def circling := (carried F Z o C flag).comp (toCircular o)
def generating := (tableless F Z o C flag).comp (toBlocks o)
def locking (m : Fin 5) := ((freshBlocks F Z o C flag).comp (toLock o)).comp (Lock.reduction (Sign.setup caps engine) m)
def forging := (freshBlocks F Z o C none).comp (toForger o)

/-! ## The terms -/
section
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : Forger F Z o)
/-- The terms on the PRF under the pairs' keys and on the hash. -/
def outer : ℝ := advantage (pairPrf F) ((toPairPrf F Z o C (Whole.Pass.clean F Z)).run A ()) +
  Whole.collision F ((toCollision F Z o C).run A ())
set_option exponentiation.threshold 600 in
/-- The terms on the lattice problems, with x at the reduction to the generator, and the price of guesses at tokens. -/
def machinery : ℝ := advantage (openingLwe o) ((opening F Z o C).run A ()) + advantage (circular o) ((circling F Z o C).run A ()) +
  x ((generating F Z o C).run A ()) + ∑ m, advantage lockLwe ((locking F Z o C m).run A ()) + 2 ^ (-131.9 : ℝ)
/-- The term y at the key-only forger, with its factor. -/
def core : ℝ := 2 ^ (1.21 : ℝ) * y ((forging F Z o C).run A)
end
/-- The two terms on PRFs for the goal barred, and the price of a search for the keys of a mask or for an opener. -/
def approving (A : Caller F Z o α) (qH M : ℕ) : ℝ := advantage (pairPrf F) ((toPairPrf F Z o C (barred F Z)).run A ()) +
  advantage (approvalPrf F) ((toApprovalPrf F Z o C (barred F Z)).run A ()) + search qH M

/-! ## The claims -/
/-- Approvals: an honest member goes on past its openers, while the approval of an honest approver is missing, only if a
PRF is broken or a search succeeds. The oracle calls before the change count like all others. If no approver is allowed,
no member is barred. -/
def Approvals : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) (α : Type)
  (A : Caller F Z o α) test, (∀ qH M, Bounded o A qH M → chance F Z o C test (barred F Z) A ≤ approving F Z o C A qH M) ∧
  (Z.approvers = false → chance F Z o C test (barred F Z) A = 0)
/-- Unforgeability at each count, with approvers, and with no term for them on a key that allows none. -/
def Unforgeable : Prop := ∀ (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms,
  ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (C : Finset Party) (ε : ℝ) (A : Forger F Z o) (qH M : ℕ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → o.Correct E ε → Bounded o A qH M →
  let bound (outer : ℝ) := tokensBound (Whole.calls qH M) (c.error ε) outer (machinery F Z o C x A) (core F Z o C y A)
  forge F Z o C c.test A ≤ bound (outer F Z o C A + approving F Z o C A qH M) ∧
  (Z.approvers = false → forge F Z o C c.test A ≤ bound (outer F Z o C A))
/-- The classical bound at a pass for the game with random functions under the keys of honest pairs, with no term on that
PRF. The keys for approvals are values of these functions, and the PRF under them stays real. No claim has this form at the other counts, or with the smaller
bound for a key with no approvers. -/
def Random : Prop := ∀ (o : Origin), ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms,
  ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (C : Finset Party) (ε : ℝ) (A : Forger F Z o) (qH M : ℕ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → o.Correct E ε → Bounded o A qH M →
  (pairPrf F false).chance (fun _ => (toPairPrf F Z o C (Whole.Pass.goal F Z)).run A ()) ≤ tokensBound (Whole.calls qH M) ε
    (Whole.collision F ((toCollision F Z o C).run A ()) + advantage (approvalPrf F) ((toApprovalPrf F Z o C (barred F Z)).run A ()) +
      search qH M) (machinery F Z o C x A) (core F Z o C y A)
/-- The bound in the quantum random oracle model, for q calls in superposition in d layers, h classical oracle calls and M
messages. The terms are those of the adversary's classical shadow. No claim bounds the chance of the goal barred for a
quantum adversary, so this is a bound on forgery only on a key that allows no approvers, where that chance is 0. -/
def QuantumUnlessBarred : Prop := ∀ (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (C : Finset Party) (ε : ℝ) (B : Attacker F Z o) (q d h M : ℕ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → o.Correct E ε → B.Caps (isOracle o) 1 q d h → (∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M) →
  let A : Forger F Z o := B.shadow
  forge F Z o C c.test A ≤ chance F Z o C Opens (barred F Z) A + quantumTokensBound (d * q + Whole.calls (q + h) M) (c.error ε)
    (outer F Z o C A) (machinery F Z o C x A) (core F Z o C y A)

/-! ## What the reductions ask of their problems

Lean counts calls, and no gates, time or memory. The work that no claim counts is listed in Whole/Statement/Pass/Costs. The
reductions to the PRFs and to the hash also run the test on short errors once (see Tamper/Costs). After the ideal key
generation these reductions and those to ring-LWE and to circular security draw once from the sampler that the adversary
names. These are six terms with approvers and four with none, and they have content only where the sampler is code. The
solvers of the generator and of the lock draw Γ at the change, and they and the forger read the centre alone. -/
/-- The calls of the reductions to the PRFs, for each goal, with the counts of Whole.PrfCosts. -/
def PrfCosts : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) (α : Type)
  (win : Whole.Pass.Aim F Z α) (A : Caller F Z o α) (qH M : ℕ), Bounded o A qH M →
  let pairs := (toPairPrf F Z o C win).run A (); let approvals := (toApprovalPrf F Z o C win).run A ()
  Asks pairs (2 ^ 13 * M) ∧ Law.Calls (fun c => ¬ (c.1.1 ≤ c.1.2 ∧ c.1 = Whole.namedPair c.2)) pairs 0 ∧
  Asks approvals (2 ^ 7 * M) ∧ Leaves (#· ≤ 16256) (Crew.directions approvals)
/-- The calls of the other solvers, and the counts of the solvers of the standard problems. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) (A : Forger F Z o)
  (qH M : ℕ), Bounded o A qH M →
  Asks ((opening F Z o C).run A ()) 1 ∧ Asks ((circling F Z o C).run A ()) 1 ∧ Asks ((generating F Z o C).run A ()) (2 ^ 64) ∧
  (∀ m, Asks ((locking F Z o C m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  (∀ i, Asks ((forging F Z o C).run A i) (qH + 2 ^ 17 * (M + 2))) ∧
  Standard.Few (forging F Z o C) (generating F Z o C) A (qH + 2 ^ 24 * (M + 2))
/-- The counts of each reduction as a quantum program, in the form of Whole.Solver.Lifted, and the quantum programs for the
standard problems. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) Z o C (B : Attacker F Z o) (q d h M : ℕ),
  B.Caps (isOracle o) 1 q d h → (∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M) →
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types) I R α)
    (mark : Bool) (k m : ℕ) : Prop := ∀ a, Lifts L (fun _ => mark) B a k q d (2 ^ 24 * (M + 2) + k * h) m
  (Row (toPairPrf F Z o C (Whole.Pass.clean F Z)) false 1 (2 ^ 13 * M) ∧ Row (toCollision F Z o C) false 1 0 ∧
    Row (opening F Z o C) false 2 1 ∧ Row (circling F Z o C) false 2 1 ∧ Row (generating F Z o C) false 2 (2 ^ 64) ∧
    (∀ m, Row (locking F Z o C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forging F Z o C) true 2 0 ∧
    ∀ a n m, (capped (served (forging F Z o C) B) (fun _ => true) a n m).Meets (fun _ => false)
      (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (forging F Z o C) (generating F Z o C) B q d (2 ^ 24 * (M + 2) + 2 * h)
end Graupel.Turns.Keys.WithTokens
