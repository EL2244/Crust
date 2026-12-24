import Graupel.Statement.Release.Costs
import Graupel.Statement.Strong.Release.Points
import Graupel.Statement.StrongCorollaries
open Graupel.Lock Graupel.Reductions
/-! # Graupel: the reductions for the strong forms at a true release, and the bounds with terms replaced

Lean counts calls, and no gates, time or memory. Each reduction is one layer around the adversary, which it runs once.
The work that no claim counts is that of Release.Costs and of OneMore.Costs: the evaluator on each block (any function,
and about 2 ^ 101 cycles for the reference code at the caps, or 2 ^ 112 with Agreed as written), the reduction's continuous
Gaussian and its two public tables of 2 ^ 38.3 entries (about 2 ^ 72 gates once), up to 2 ^ 91.6 written values that a
call in superposition reads, and private random oracles on unboundedly many points. The reduction to the PRF keeps up to 2 ^ 67 entries with their hashes.
Its verdict computes the picked points again, with up to 8,960 calls of its own oracles for each step in the log, which
Lifted counts, and it scans the log and the entries to find the released attempts. The scan is enough by reading, since
the steps of an honest signer name the values over which the verdict ranges, and no claim shows it. At 2 ^ 64 messages the
forger makes about 2 ^ 87 calls of the hash. The solvers that play the ideal signer keep one point of 832 bytes for each
attempt, and test each listed signature against the points of released attempts. With an index on the records these tests
take about linear time. The layer sifting drops repeated signatures, by pairs as written and in time n log n by sorting.
The three forms are the one-more form, whose reductions List shares, the strong form and the form by points.

In the corollaries the generator's term stays or gives way to 60 terms on LWE modulo 769, which is no usual instance.
Key-only forgery stays, or gives way to MLWE and SelfTargetMSIS with two calls of the hash, or, for classical adversaries,
to EUF-CMA of the stock signer. The factor 2 ^ 1.21 falls on that whole term. MSIS stands beside it as a term of its own,
so no claim here ends at strong unforgeability of the stock signer. For the one-more and strong forms the reductions to
MSIS are those of the claims at the last message, where StrongCorollaries names their quantum programs. For the form by
points Lifted names it. -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.OneMore (packing packed toMsis advMsis)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-- The reduction to the PRF asks for at most 2 ^ 14 (M + 2) values; those to the opening key and to circular security ask
once; the reduction to the generator asks for at most 2 ^ 64 blocks, and that to each lock secret for at most
2 ^ 60 * 768 * 64 rows; and the key-only forger calls the hash at most k times. -/
def Asked (A : Adversary F T N) (M k : ℕ) : Prop :=
  Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks (toOpening.run (central F T N C A) ()) 1 ∧
  Asks (toCircular.run (central F T N C A) ()) 1 ∧
  Asks ((toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) ∧
  (∀ m, Asks ((reduction (Sign.setup caps engine) m).run ((toLock caps engine).run (freshBlocks F T N C A)) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((toForger caps engine).run (freshBlocks F T N C A) x) k
/-- These counts hold for an adversary with at most qH calls of oracles and M messages, at k = qH + 14 n + 2 ^ 23 (M + 2)
for n checked signatures, and at 8 n more by points. The reductions to MSIS do not call their problem's hash. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (qH M : ℕ),
  (∀ (A : ManyAdversary F T N) n, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    (∀ x, Asks ((toMsis F T N C n).run A x) 0) ∧ Asked F T N C (packed F T N n A) M (qH + 14 * n + 2 ^ 23 * (M + 2))) ∧
  (∀ A : StrongAdversary F T N, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    (∀ x, Asks ((toMsis F T N C 2).run (Marked.both F T N A) x) 0) ∧
    Asked F T N C (packed F T N 1 (single F T N A)) M (qH + 14 + 2 ^ 23 * (M + 2))) ∧
  ∀ (A : ManyAdversary F T N) n, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    (∀ x, Asks ((toMsis F T N C n).run (sifted F T N n A) x) 0) ∧
    Asked F T N C (packed F T N n (sifted F T N n A)) M (qH + 22 * n + 2 ^ 23 * (M + 2))

namespace Solver
/-- The first layer for the strong form: it packs the first signature alone. For the one-more form it is packing. -/
def alone := (Marked.Solver.mapping F T N fun y : Forgery types × Sig => (y.1.origin, y.1.msg, [y.1.sig])).comp (packing F T N 1)
/-- The first layer for the form by points. -/
def sorted (n : ℕ) := (sifting F T N n).comp (packing F T N n)
/-- The reduction to MSIS for the form by points. -/
def msis (n : ℕ) := (sifting F T N n).comp (toMsis F T N C n)
variable {Q : Type} {R : Q → Type} (P : Layer (Given E) R α (Given E) (Moves F T N) (Forgery types))
/-- The reduction to the PRF, below the first layer P. The adversary above P has the game's interface here, and two more
oracles in Seeded. -/
def keyed := P.comp (toPrf F T N C)
/-- The search for a collision of the hash. -/
def collision := P.comp (toCollision F T N C)
/-- The layers down to one ideal signer. -/
def central := ((((P.comp (toWide F T N C)).comp (Reductions.control (rosters E T N C) (links F T N C) caps _)).comp
  (toHanded (rosters E T N C) (links F T N C) caps _)).comp (toHeld (rosters E T N C) _)).comp (toSign (rosters E T N C) caps 0 _)
/-- The same, once the table is uniform. -/
def tableless := (central F T N C P).comp (toCore engine.toEngine)
/-- The same, once the blocks are fresh. -/
def freshBlocks := (tableless F T N C P).comp toInner
/-- The reduction to ring-LWE under the opening key. -/
def opening := (central F T N C P).comp toOpening
/-- The reduction to circular security. -/
def circular := (central F T N C P).comp toCircular
/-- The reduction to the generator. -/
def generator := (tableless F T N C P).comp (toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number m. -/
def lock (m : Fin 5) := ((freshBlocks F T N C P).comp (toLock caps engine)).comp (reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks F T N C P).comp (toForger caps engine)
/-- The layers around A give the advantages that the bounds name for A'. -/
def Names (A : Given E → Prog Q R α) (A' : Adversary F T N) : Prop :=
  advPrf F T N C A' = advantage (prf F) ((keyed F T N C P).run A ()) ∧
  advCollision F T N C A' = Graupel.collision F ((collision F T N C P).run A ()) ∧
  advOpening F T N C A' = advantage openingLwe ((opening F T N C P).run A ()) ∧
  advCircular F T N C A' = advantage Graupel.circular ((circular F T N C P).run A ()) ∧
  advGenerator F T N C A' = advantage Graupel.generator ((generator F T N C P).run A ()) ∧
  advLock F T N C A' = ∑ m, advantage lockLwe ((lock F T N C P m).run A ()) ∧
  advForgery F T N C A' = World.rom.nma65 true ((forger F T N C P).run A)
/-- This holds for the three forms. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ n (A : ManyAdversary F T N), Names F T N C (packing F T N n) A (packed F T N n A)) ∧
  (∀ A : StrongAdversary F T N, Names F T N C (alone F T N) A (packed F T N 1 (single F T N A))) ∧
  ∀ n (A : ManyAdversary F T N), Names F T N C (sorted F T N n) A (packed F T N n (sifted F T N n A)) ∧
    advMsis F T N C n (sifted F T N n A) = World.rom.msis65 ((msis F T N C n).run A)
/-- For an adversary with q calls in superposition in d layers, h classical oracle calls and M messages, each reduction
makes at most k oracle calls for each call in superposition (2 k in the usual model), own + k h classical oracle calls,
and m classical calls to its problem. The mark o names the problem's own oracle, which is the hash of FIPS 204 for the
forger. Of the forger's two calls, at most one goes to that hash. This is stated before the routines are unrolled, and the
usual model has the count 4 q alone. The further solvers of MLWE, SelfTargetMSIS and LWE have the counts of
StandardSolvers. -/
def Rows (B : Quantum.Attacker (Given E) Q R α) (q d h M own : ℕ) : Prop :=
  let Row {I Q' β : Type} {R' : Q' → Type} (L : Layer (Given E) R α I R' β) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (own + k * h) m
  Row (keyed F T N C P) false 1 (2 ^ 14 * (M + 2)) ∧ Row (collision F T N C P) false 1 0 ∧
  Row (opening F T N C P) false 2 1 ∧ Row (circular F T N C P) false 2 1 ∧ Row (generator F T N C P) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F T N C P m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N C P) true 2 0 ∧
  (∀ a k m, (capped (Proof.Solver.served (forger F T N C P) B) (fun _ => true) a k m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (forger F T N C P) (generator F T N C P) B q d (own + 2 * h)
/-- This holds for the three forms, at own = 2 ^ 23 (M + 2) + 14 n for n checked signatures, and at 8 n more by points. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (q d h M : ℕ),
  (∀ n (B : QuantumManyAdversary F T N), B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Rows F T N C (packing F T N n) B q d h M (2 ^ 23 * (M + 2) + 14 * n)) ∧
  (∀ B : QuantumStrongAdversary F T N, B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Rows F T N C (alone F T N) B q d h M (2 ^ 23 * (M + 2) + 14)) ∧
  ∀ n (B : QuantumManyAdversary F T N), B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Rows F T N C (sorted F T N n) B q d h M (2 ^ 23 * (M + 2) + 22 * n) ∧
    ∀ a, Lifts (msis F T N C n) (fun _ => false) B a 1 q d (2 ^ 23 * (M + 2) + 22 * n + h) 0
/-- The counts of the further solvers for classical adversaries. -/
def Few : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (qH M : ℕ),
  (∀ n (A : ManyAdversary F T N), (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    let P := packing F T N n
    Standard.Few (forger F T N C P) (generator F T N C P) A (qH + (2 ^ 23 * (M + 2) + 14 * n))) ∧
  (∀ A : StrongAdversary F T N, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    let P := alone F T N
    Standard.Few (forger F T N C P) (generator F T N C P) A (qH + (2 ^ 23 * (M + 2) + 14))) ∧
  ∀ n (A : ManyAdversary F T N), (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    let P := sorted F T N n
    Standard.Few (forger F T N C P) (generator F T N C P) A (qH + (2 ^ 23 * (M + 2) + 22 * n))
end Solver

/-! ## The bounds with two terms replaced -/
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- A bound f on the terms for A', with x in place of the generator's term and y in place of the forger's chance. -/
def replaced (f : ℝ → ℝ → ℝ → ℝ) (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types))
    (A : Threshold.Adversary (scheme F T N) α) (A' : Adversary F T N) : ℝ := f (advPrf F T N C A' + advCollision F T N C A')
  (advOpening F T N C A' + advCircular F T N C A' + x ((Solver.generator F T N C P).run A ()) + advLock F T N C A')
  (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C P).run A))
/-- The three classical bounds. -/
def UnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (A : ManyAdversary F T N) n,
    (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
    forgeMore F T N C A ≤ advMsis F T N C n A +
      replaced F T N C x y (bound (calls (qH + 7 * n) M) ε) (packing F T N n) A (packed F T N n A)) ∧
  (∀ A : StrongAdversary F T N, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    let n := calls (qH + 7) M
    forgeStrong F T N C A ≤ advMsis F T N C 2 (Marked.both F T N A) + n ^ 2 / 2 ^ 387 +
      replaced F T N C x y (bound n ε) (Solver.alone F T N) A (packed F T N 1 (single F T N A))) ∧
  ∀ (A : ManyAdversary F T N) n,
    (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
    forgePoints F T N C A ≤ advMsis F T N C n (sifted F T N n A) +
      replaced F T N C x y (bound (calls (qH + 11 * n) M) ε) (Solver.sorted F T N n) A (packed F T N n (sifted F T N n A))
/-- The three quantum bounds. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (B : QuantumManyAdversary F T N) n, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
    let A : ManyAdversary F T N := B.shadow
    forgeMore F T N C A ≤ advMsis F T N C n A + replaced F T N C x y
      (quantumBound (d * q + calls (q + (h + 7 * n)) M) ε) (packing F T N n) A (packed F T N n A)) ∧
  (∀ B : QuantumStrongAdversary F T N, B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A : StrongAdversary F T N := B.shadow; let n := calls (q + (h + 7)) M; let D := d * q + n
    forgeStrong F T N C A ≤ advMsis F T N C 2 (Marked.both F T N A) + D * n / 2 ^ 379 +
      replaced F T N C x y (quantumBound D ε) (Solver.alone F T N) A (packed F T N 1 (single F T N A))) ∧
  ∀ (B : QuantumManyAdversary F T N) n, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
    let A : ManyAdversary F T N := B.shadow
    forgePoints F T N C A ≤ advMsis F T N C n (sifted F T N n A) + replaced F T N C x y
      (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε) (Solver.sorted F T N n) A (packed F T N n (sifted F T N n A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
end Graupel.Release.Marks
