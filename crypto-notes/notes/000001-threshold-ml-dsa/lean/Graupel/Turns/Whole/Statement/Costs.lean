import Graupel.Statement.Challengers
import Graupel.Statement.Reductions.Lifting
import Graupel.Turns.Crew.Statement.Costs
import Graupel.Turns.Whole.Statement.Claim
/-! # Graupel with tokens and by turns: what the reductions ask of their problems

Lean counts calls, and no gates, time or memory. Each reduction is one layer around the adversary, which it runs once.
The games of the two PRFs and of the forger have no cap, and the claims count their calls. The search for a collision of
the hash calls no game, so it has a row in Lifted alone. No quantum claim names the PRF for approvals.

The work that no claim counts is that of Graupel's reductions, which Graupel/Statement/Costs and
Graupel/Statement/LastMessage/Costs list, and the following. The figures are computed at the caps, which allow 7 * 2 ^ 64
pairs of an honest member and an attempt.
* From Graupel's lists: the evaluator may be any function. A call in superposition reads written values, 2 ^ 91.6 in the
  lock's solvers and 2 ^ 84.6 in the generator's solver and the forger. The reduction to key-only forgery reads two public tables of 2 ^ 38.3
  entries, which take about 2 ^ 72 gates once by the estimate of proofs/graupel.md.
* The reductions to the PRFs and to the hash run the dealer and the honest parties' steps, with one run of the evaluator
  for each party and block. At the end the reductions to the PRFs test their goal on the log, by scans over all entries
  and two calls of their private H for each command that names a message.
* The claims count values of the PRF, and not their lengths. The noise on one lock is one value of 5.2 MB. For one attempt
  a member reads 6.6 MB of coins and up to 4.1 MB of pads, so up to 2 ^ 90.2 bytes in all. The layers toCollision and
  toApprovalPrf keep these values in their private functions.
* The reduction to the hash keeps each input that an honest party hashed, up to 2 ^ 70.5: nine for each member and attempt,
  three for each signing run and five for each block. It compares all pairs, in 2 ^ 141 steps as written.
* The layer toHanded keeps 29,441 values for each member, attempt and each of four steps, so 2 ^ 83.7 values, under names
  that hold whole blocks.
* At each message, toWide and the reductions to the PRFs and to the hash test the caps and the started runs on the whole
  log, and at each reply the rules on sums search the list of tested replies. As written this work is quadratic in M.
  With an index on the records, these scans and the search for a collision take about linear time.
* The layer toTokens keeps a token for each opened attempt, and 3,840 symbols of eleven bits and a masked z for each
  lock. It decodes one string and makes one oracle call for each reply that passes. The layer ownMasks is a device of the
  proof. By reading, no call from above reaches its private oracle, so it keeps no value.
* The oracle calls that Lifted counts include calls of private random oracles on unboundedly many points, so each term
  of the quantum bound is an advantage beside random oracles. This count is loose. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Common Common.Threshold
open Common (Layer)
open Graupel.Proof Graupel.Proof.Two.Whole.Wide Graupel.Reductions
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Proof.Solver (Lifts capped served)

/-- The pair of parties that an input of the PRF names. -/
def namedPair : PrfInput ⊕ Keyed → Party × Party
  | .inl (.pad i j ..) | .inl (.gate i j ..) | .inr (.pad i j ..) => (i, j)
  | .inl (.coins i ..) | .inr (.token i ..) => (i, i)
  | .inr (.approvalKey d) => (d.lo, d.hi)
/-- For each goal, and an adversary that sends at most M messages and calls the oracles any number of times: the reduction
to the PRF under the pairs' keys asks for at most 2 ^ 13 M values. Each is under the key of a pair i ≤ j (8,256 keys), on
an input that names this pair, so no input is asked under two keys. The reduction to the PRF for approvals asks for at
most 2 ^ 7 M values, in at most 16,256 directions. Both problems have many keys, and no claim takes the step to one key. -/
def PrfCosts : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type) (win : Goal (scheme F Z) α)
  (A : Adversary F Z α) (qH M : ℕ), Bounded F Z A qH M →
  let pairs := (toPairPrf F Z C win).run A (); let approvals := (toApprovalPrf F Z C win).run A ()
  Asks pairs (2 ^ 13 * M) ∧ Law.Calls (fun c => ¬ (c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2)) pairs 0 ∧
  Asks approvals (2 ^ 7 * M) ∧ Leaves (#· ≤ 16256) (Crew.directions approvals)
/-- The reduction toPairPrf, which also keeps the inputs that honest parties hashed in their steps, and returns them beside
its verdict. -/
def toPairListed {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α : Type} (win : Goal (scheme F Z) α) :
    Layer (Given E) (Moves F Z) α Unit PairCall.Ans (Bool × List (Hashed E)) :=
  let ora (z : Oracle) : Prog (PairCall ⊕ Oracle) (Two PairCall.Ans Oracle.Ans) z.Ans := call (Sum.inr z)
  { σ := Config (scheme F Z) × List (Hashed E), Z := Oracle, V := Oracle.Ans, ν := Oracle.dist
    first _ := (fun y => (y.1, y.2, [])) <$> opening F Z C fun z => ora (.inl z)
    host := hosting F Z (fun z _ u => (·, u) <$> ora z) fun r x s _ u =>
      (step Z s r x).serve (listing F C ora (fun c => call (Sum.inl c)) s.secrets) u
    last a g := (fun b => (decide b, g.2)) <$> (win a g.1).via ora }
/-- Runs a program, and returns its result with the list of its calls. -/
def withCalls {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Prog Q R (β × List Q) :=
  p.serve (fun c l => (·, c :: l) <$> call c) []
/-- Under each key, tokens on one party, string and context name one size T, and pads on z on one pair and context name
one guard g. -/
def SameSize (l : List PairCall) : Prop := ∀ k,
  (∀ i s T T' x, (k, .inr (.token i s T x)) ∈ l → (k, .inr (.token i s T' x)) ∈ l → T = T') ∧
  ∀ i j g g' x, (k, .inr (.pad i j g x)) ∈ l → (k, .inr (.pad i j g' x)) ∈ l → g = g'
/-- Two different inputs of the list have one hash. -/
def Collides {E : Evaluator} (F : Primitives E) (l : List (Hashed E)) : Prop := ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ F.hash x = F.hash y
/-- In pairPrf the input of a token names the size T of the crew, the input of a pad on z names the guard g, and the ideal
game answers each size afresh. A PRF such as KMAC can read all sizes from one stream, on an input that holds neither T nor g.
For such a PRF two calls that differ in T or g alone win pairPrf, so the term advPairPrf can be small only because the
reduction makes no such calls.

For each goal and adversary, toPairListed makes the calls of toPairPrf and gives its verdict, so it has the advantage
advPairPrf. On all answers, its calls name one size for each token and each pad on z, unless two different inputs that
honest parties hashed in this run have one hash. Against random functions such a collision has the chance advCollision at
most.

Streams takes the step from here to a PRF whose input holds neither T nor g, at one more term advCollision and a term on the
sampler for each term advPairPrf. The bounds leave these terms out. -/
def OneSize : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type) (win : Goal (scheme F Z) α)
  (A : Adversary F Z α), let listed := (toPairListed F Z C win).run A ()
  Prod.fst <$> listed = (toPairPrf F Z C win).run A () ∧
  advantage (pairPrf F) (Prod.fst <$> listed) = advPairPrf F Z C win A ∧
  Leaves (fun y => SameSize y.2 ∨ Collides F y.1.2) (withCalls listed) ∧
  (pairPrf F false).chance (fun _ => (fun y => decide (Collides F y.2)) <$> listed) ≤ advCollision F Z C A
/-- For an adversary with at most qH calls of oracles and M messages: the reductions to the opening key and to circular
security ask once; the reduction to the generator asks for at most 2 ^ 64 blocks, and that to each lock secret for at most
2 ^ 60 * 768 * 64 rows; and the key-only forger calls the hash at most qH + 2 ^ 17 (M + 2) times. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
  (qH M : ℕ), Bounded F Z A qH M →
  Asks (Sign.Tokens.toOpening.run (carried F Z C A flag) ()) 1 ∧
  Asks (Sign.Tokens.toCircular.run (carried F Z C A flag) ()) 1 ∧
  Asks ((Sign.Tokens.toBlocks caps engine).run (tableless F Z C A flag) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Lock.reduction (Sign.setup caps engine) m).run ((Sign.Tokens.toLock caps engine).run (freshBlocks F Z C A flag)) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((LastMessage.toForger caps engine).run (freshBlocks F Z C A none) x) (qH + 2 ^ 17 * (M + 2))

namespace Solver
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
/-- A layer from the adversary to the game on single attempts. It runs the evaluator for the honest parties. -/
abbrev Top := Layer (Given E) (Moves F Z) (Forgery types) (Two.Up.Given (setup E Z C))
  (Tokens.Call.Reply (C := caps) (S := setup E Z C)) Sign.Output
section
variable {F Z C} (top : Top F Z C) (raised : Sign.Output)
/-- The layers from the adversary down to Graupel's ideal signer, as one layer. -/
def carried := (((((top.comp (Tokens.control (rosters E Z C) (links F Z C) caps _)).comp
  (Tokens.toHanded (rosters E Z C) (links F Z C) caps _)).comp (Two.Up.Tokens.Held.toHeld (rosters E Z C) _)).comp
  (Two.Up.Tokens.Held.toSign (rosters E Z C) caps 0 _)).comp (Sign.Tokens.ownMasks engine)).comp
  (Sign.Tokens.toTokens engine raised)
/-- The same, once the table is uniform. -/
def tableless := (carried top raised).comp (toCore engine.toEngine)
/-- The same, once the blocks are fresh. -/
def freshBlocks := (tableless top raised).comp toInner
end
/-- The first layer for the counts at approval and at the locks. -/
def watching : Top F Z C := (toWide F Z C).comp (Tokens.watch (rosters E Z C) caps)
/-- The reduction to ring-LWE under the opening key. -/
def opening := (carried (watching F Z C) flag).comp Sign.Tokens.toOpening
/-- The reduction to circular security. -/
def circular := (carried (watching F Z C) flag).comp Sign.Tokens.toCircular
/-- The reduction to the generator. -/
def generator := (tableless (watching F Z C) flag).comp (Sign.Tokens.toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number m. -/
def lock (m : Fin 5) :=
  ((freshBlocks (watching F Z C) flag).comp (Sign.Tokens.toLock caps engine)).comp (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks (watching F Z C) none).comp (LastMessage.toForger caps engine)
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C (A : Adversary F Z (Forgery types)),
  advOpening F Z C A = advantage openingLwe ((opening F Z C).run A ()) ∧
  advCircular F Z C A = advantage Graupel.circular ((circular F Z C).run A ()) ∧
  advGenerator F Z C A = advantage Graupel.generator ((generator F Z C).run A ()) ∧
  advLock F Z C A = ∑ m, advantage lockLwe ((lock F Z C m).run A ()) ∧
  advForgery F Z C A = World.rom.nma65 true ((forger F Z C).run A)
variable {F Z} in
/-- For an adversary B with q calls in superposition in d layers, h classical oracle calls and M messages, the reduction L
makes at most k oracle calls for each call in superposition, 2 ^ 24 (M + 2) + k h classical oracle calls, and m classical
calls to its problem. The mark o says whether calls to the problem count as oracle calls. -/
def Lifting (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ) {I Q α : Type}
    {R : Q → Type} (L : Layer (Given E) (Moves F Z) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
  ∀ a, Lifts L (fun _ => o) B a k q d (2 ^ 24 * (M + 2) + k * h) m
/-- The rows of the reductions that QuantumUnlessBarred names. Of the forger's two calls, at most one goes to the hash of
FIPS 204. This is stated before the routines are unrolled, and the usual model has the count 4 q in 4 d layers alone. The
forger's classical calls of that hash are bounded only by the count of all its classical oracle calls. At 2 ^ 100 messages
its term in M is 2 ^ 124, where that of Costs is 2 ^ 117. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C
  (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  Lifting B q d h M (toPairPrf F Z C (clean F Z)) false 1 (2 ^ 13 * M) ∧ Lifting B q d h M (toCollision F Z C) false 1 0 ∧
  Lifting B q d h M (opening F Z C) false 2 1 ∧ Lifting B q d h M (circular F Z C) false 2 1 ∧
  Lifting B q d h M (generator F Z C) false 2 (2 ^ 64) ∧
  (∀ m, Lifting B q d h M (lock F Z C m) false 2 (2 ^ 60 * 768 * 64)) ∧
  Lifting B q d h M (forger F Z C) true 2 0 ∧ ∀ a n m, (capped (served (forger F Z C) B) (fun _ => true) a n m).Meets
    (fun _ => false) (Law.Calls (onBelow fun _ => true) · 1) q d 0
/-- A quantum program that stands for a layer with classical calls to the game of the PRF wins this game, beside the
layer's private oracles, with the chance of the layer's run. So the program in the first row of Lifted has the advantage
advPairPrf of the shadow. Graupel/Statement/Challengers says the same of the other problems. -/
def PairHosted : Prop := ∀ (E : Evaluator) (F : Primitives E) (b : Bool), Graupel.Solver.Hosted (pairPrf F b)
end Solver
end Graupel.Turns.Whole
