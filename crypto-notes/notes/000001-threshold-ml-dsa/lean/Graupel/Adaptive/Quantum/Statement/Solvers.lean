import Graupel.Adaptive.Quantum.Statement.Claim
import Graupel.Statement.StrongCorollaries
/-! # Graupel under adaptive corruption: the reductions are quantum programs with counted calls

Each reduction is one layer around the adversary, and a named quantum program stands for its run, as in
Graupel.Statement.Solvers. That program has the same chance in the problem's game, and it may call the layer's private
random oracles in superposition. So each term is an advantage beside random oracles on unboundedly many points.

Lean counts calls, and no gates, time or memory. The work that Adaptive.Whole.Statement.Costs and
Graupel.Statement.Solvers list lies outside the counts here too: each solver runs the evaluator and the hash, which may be
any functions, and one layer draws 2 ^ 90 to 2 ^ 97 values as written. The figures below are those at the caps and at
2 ^ 64 moves, counted by hand from the code as written.
* To answer a call in superposition, a solver reads what its layers have written: these pads, the explained coins (2 ^ 89.6
  bytes), the lock's matrices (2 ^ 91.6 values), the masks of the layer late (2 ^ 77 values), 2 ^ 75 gate values, openers,
  masked openers, unlock strings, batches and the coins of lists. This takes memory of up to 2 ^ 97 values with addresses in
  superposition. As written, a call also searches these records, with such memory too: the chain of solved pads
  (2 ^ 75.4 links), the list of openers (2 ^ 66.8) and the lists of coins (keptAt). That is 2 ^ 203 tests at 2 ^ 128 calls.
  A test may hash the table (269 MB) or whole blocks again, so in bytes a call costs up to 2 ^ 105.6, which is 2 ^ 169.6 at
  2 ^ 64 calls. The price of ML-DSA-65 is about 2 ^ 164.3 for a quantum solver, which is the like model here, and 2 ^ 181 for a
  classical one. The tests pass these prices from 2 ^ 88.9 and 2 ^ 105.6 calls on, and the bytes from 2 ^ 58.7 and 2 ^ 75.4.
* The layer imitate walks all lists of commitments after each request reveal or bare, refused ones too, and a corruption
  sends bare for each earlier input of its party. Each step of the walk searches the lists and the commitments again
  (Ripe). This comes to 2 ^ 189 to 2 ^ 200 tests, and to 2 ^ 218 in bytes hashed, and it passes 2 ^ 164 in bytes from about 2 ^ 46 moves and in tests from about 2 ^ 55.7 moves
  on. So all terms but that on collisions have
  content at the caps only for a form that indexes all records and keeps their digests, which no claim writes.
* Each solver makes up to 2 ^ 99 classical oracle calls. The key-only forger calls the hash 2 ^ 92 times, and the solvers of
  MLWE and SelfTargetMSIS have the count 2 ^ 99 alone. To do without its private oracles, a solver needs a quantum-secure
  PRF, which no claim prices: a polynomial of degree 2 ^ 99 costs 2 ^ 198 products over these calls.
* At each step all solvers, that for collisions too, count the requested attempts for the cap by no written algorithm, which is
  about 2 ^ 140 steps by sorting and 2 ^ 194 by pairs.
* In the usual model a solver makes 4 q calls in 4 d layers.

In FromStandard, SelfTargetMSIS is the form with two calls of the hash, and no claim takes the step to the published form
for quantum solvers. The library's quantum step would add 2 ^ (-57) or more to this advantage at 2 ^ 99 calls, which outweighs all small terms.
At the two later counts the factor 2 ^ 1.21 falls on the whole term that replaces key-only forgery, where proofs/adaptive-quantum-graupel.md has it on
SelfTargetMSIS alone. LWE modulo 769 is no usual instance, and each of its solvers takes up to 2 ^ 75 samples. The terms on
the hash, the opening key, circular security and the lock stay. Graupel.Statement.StandardSolvers has the other limits. -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Proof.Solver (Lifts capped served)
namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)
/-- The chain down to the game with one ideal signer, then with a uniform table, then on fresh blocks. -/
def central := ((front F T N).comp (Wide.Steady.imitate F T N)).comp (Sums.Steady.toSign E T)
def tableless := (central F T N).comp (Signer.toCore caps engine)
def freshBlocks := (tableless F T N).comp (Signer.toInner caps)
/-- The solvers of ring-LWE under the opening key, of circular security, of the generator and for lock secret m. -/
def opening := (central F T N).comp (Signer.toOpening rel)
def circular := (central F T N).comp (Signer.toCircular rel)
def generator := (tableless F T N).comp (Signer.toBlocks caps engine rel)
def lock (m : Fin 5) := ((freshBlocks F T N).comp (Signer.toLock caps engine rel)).comp (Centre.reduction (Sign.setup caps engine) m)
/-- The key-only forger. -/
def forger := ((freshBlocks F T N).comp (Signer.late caps engine)).comp (Signer.toForger rel)
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel (A : Adversary F T N),
  Signer.machinery rel (Steady.central F T N A) = advantage openingLwe ((opening F T N rel).run A ()) +
    advantage Graupel.circular ((circular F T N rel).run A ()) + advantage Graupel.generator ((generator F T N rel).run A ()) +
    ∑ m, advantage lockLwe ((lock F T N rel m).run A ()) ∧
  Signer.advForgery rel (Steady.central F T N A) = World.rom.nma65 true ((forger F T N rel).run A)
/-- The cap on a reduction's own classical oracle calls, those of its private oracles among them, for M moves. -/
def own (M : ℕ) : ℕ := 2 ^ 35 * (M + 2)
/-- Each reduction makes at most k oracle calls for each call in superposition, own M + k h classical oracle calls, and m
classical calls to its problem. The mark o says whether calls to the problem count as oracle calls, which holds for the
forger alone, whose problem answers the hash of FIPS 204. Of the forger's two calls, at most one goes to that hash, and
its own steps call the hash at most 2 ^ 28 (M + 1) times. The further solvers of MLWE, SelfTargetMSIS and LWE have the same
counts. -/
def Lifted : Prop := Always fun E F T N B _ q d h M => ∀ rel,
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Falls.Given E) (Falls.Moves F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (own M + k * h) m
  Row (Falls.toCollision F T N) false 1 0 ∧ Row (opening F T N rel) false 2 1 ∧ Row (circular F T N rel) false 2 1 ∧
  Row (generator F T N rel) false 2 (2 ^ 64) ∧ (∀ m, Row (lock F T N rel m) false 2 (2 ^ 60 * 768 * 64)) ∧
  Row (forger F T N rel) true 2 0 ∧
  (∀ a n m, (capped (served (forger F T N rel) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  (forger F T N rel).Own Move.isOracle (onBelow fun _ => true) B.shadow (2 ^ 28 * (M + 1)) ∧
  Standard.Solved (forger F T N rel) (generator F T N rel) B q d (own M + 2 * h)
end Solver
/-- The three bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop := Always fun _ F T N B ε q d h M =>
  let A : Adversary F T N := B.shadow
  let limit (rel : Bool) := bound (d * q + calls (q + h) M) ε (advCollision F T N A)
    (advantage openingLwe ((Solver.opening F T N rel).run A ()) + advantage circular ((Solver.circular F T N rel).run A ()) +
      x ((Solver.generator F T N rel).run A ()) + ∑ m, advantage lockLwe ((Solver.lock F T N rel m).run A ()))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger F T N rel).run A))
  forge F T N .opened A ≤ limit false ∧ forge F T N .answered A ≤ limit true ∧ forgeUnreleased F T N A ≤ limit true
/-- The generator's term stays or gives way to LWE, and key-only forgery stays or gives way to MLWE and SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, UnforgeableWith x y
end Graupel.Adaptive.Steady
