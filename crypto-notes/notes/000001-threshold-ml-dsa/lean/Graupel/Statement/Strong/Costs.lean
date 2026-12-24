import Graupel.Statement.Costs
import Graupel.Statement.Reductions.Lifting
import Graupel.Statement.Strong.Claim
open Graupel.LastMessage Graupel.Lock Graupel.OneMore Graupel.Reductions
/-! # Graupel: what the reductions for strong unforgeability ask of their problems

Lean counts calls, and no gates, time or memory. Each reduction is one layer around the adversary, which it runs once,
and each runs the evaluator. The reductions to MSIS and to the PRF play the real game, and the search for a collision
plays it with random functions, all on oracles of their own, with the hash of FIPS 204 among them. The verdict of
toPrfMarked asks, 56 times for each answer of step W2, whether an attempt was answered. This is written with a
quantifier over views and values. The events of one honest signer fix both, so it is a scan of the log, and about linear
with an index.

The work that no claim counts is that of Costs and Solvers. At the caps it holds the evaluator on each block (any
function, and about 2 ^ 101 cycles for the reference code), the reduction's continuous Gaussian and its two public tables
of 2 ^ 38.3 entries (about 2 ^ 72 gates once, and 2 ^ 27 an attempt), up to 2 ^ 91.6 written values that a call in superposition reads, and
private random oracles on unboundedly many points. The claims bind calls alone, so each row, that for MSIS among them,
has content through its written layer. The forger's count of hash calls passes 2 ^ 88 at 2 ^ 64 messages, so its term is
read at that count. The count is loose, since its proof also pays for calls of private oracles. -/
noncomputable section
namespace Graupel.Marked
open Classical Finset Common Common.Threshold
open Common (Layer Nothing)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.OneMore (toMsis toPrfMarked marking guard drop)

/-- For an adversary with at most qH calls of oracles and M messages: the reduction to MSIS does not call the problem's
hash; the reduction to the PRF asks for at most 2 ^ 14 values for each message; those to the opening key and to circular
security ask once; the reduction to the generator asks for at most 2 ^ 64 blocks, and that to each lock secret for at
most 2 ^ 60 * 768 * 64 rows; and the key-only forger calls the hash at most qH + 2 ^ 24 (M + 2) times. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : StrongAdversary F T N) (qH M : ℕ),
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) → let A' := first F T N A
  (∀ x, Asks ((toMsis F T N C 2).run (both F T N A) x) 0) ∧
  Asks ((toPrfMarked F T N C).run A' ()) (2 ^ 14 * (M + 2)) ∧
  Asks (LastMessage.toOpening.run (central F T N C A') ()) 1 ∧
  Asks (LastMessage.toCircular.run (central F T N C A') ()) 1 ∧
  Asks ((Sign.Blind.toBlocks caps engine).run (tableless F T N C A') ()) (2 ^ 64) ∧
  (∀ m, Asks ((reduction (Sign.setup caps engine) m).run ((Sign.Blind.toLock caps engine).run (freshBlocks F T N C A')) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((OneMore.toForger caps engine).run (freshBlocks F T N C A') x) (qH + 2 ^ 24 * (M + 2))

namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The layer that passes every move on, and maps the output by f. -/
def mapping {α β : Type} (f : α → β) : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) β where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x u := (·, u) <$> call (R := Two (Moves F T N) Nothing) (Sum.inl x)
  last a _ := pure (f a)
/-- The layer that keeps the first signature alone. -/
def keeping := mapping F T N fun y : Forgery types × Sig => y.1
/-- The reduction to MSIS, on both signatures. -/
def msis := (mapping F T N fun y : Forgery types × Sig => (y.1.origin, y.1.msg, [y.1.sig, y.2])).comp (toMsis F T N C 2)
/-- The reduction to the PRF. -/
def keyed := (keeping F T N).comp (toPrfMarked F T N C)
/-- The search for a collision of the hash. -/
def collision := (keeping F T N).comp (toCollision F T N C)
/-- The chain down to the game on sums over honest parties. -/
def handed := (((keeping F T N).comp ((toWide F T N C).comp (marking (rosters E T N C) caps))).comp
  (Reductions.control (rosters E T N C) (links F T N C) caps _)).comp (toHanded (rosters E T N C) (links F T N C) caps _)
/-- The chain down to the game with one ideal party. -/
def central := (((handed F T N C).comp (OneMore.guard caps (setup E T N C))).comp (toHeld (rosters E T N C) _)).comp
  (toSign (rosters E T N C) caps 0 _)
/-- The same, once the table is uniform. -/
def tableless := (central F T N C).comp (toCore engine.toEngine)
/-- The same, once the blocks are fresh. -/
def freshBlocks := ((tableless F T N C).comp toInner).comp (drop caps)
/-- The reduction to ring-LWE under the opening key. -/
def opening := (central F T N C).comp LastMessage.toOpening
/-- The reduction to circular security. -/
def circular := (central F T N C).comp LastMessage.toCircular
/-- The reduction to the generator. -/
def generator := (tableless F T N C).comp (Sign.Blind.toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number `m`. -/
def lock (m : Fin 5) := ((freshBlocks F T N C).comp (Sign.Blind.toLock caps engine)).comp (reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks F T N C).comp (OneMore.toForger caps engine)
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : StrongAdversary F T N), let A' := first F T N A
  advMsis F T N C 2 (both F T N A) = World.rom.msis65 ((msis F T N C).run A) ∧
  advPrf F T N C A' = advantage (prf F) ((keyed F T N C).run A ()) ∧
  advCollision F T N C A' = Graupel.collision F ((collision F T N C).run A ()) ∧
  advOpening F T N C A' = advantage openingLwe ((opening F T N C).run A ()) ∧
  advCircular F T N C A' = advantage Graupel.circular ((circular F T N C).run A ()) ∧
  advGenerator F T N C A' = advantage Graupel.generator ((generator F T N C).run A ()) ∧
  advLock F T N C A' = ∑ m, advantage lockLwe ((lock F T N C m).run A ()) ∧
  advForgery F T N C A' = World.rom.nma65 true ((forger F T N C).run A)
/-- For an adversary with q calls in superposition in d layers, h classical oracle calls and M messages, each reduction
makes at most k oracle calls for each call in superposition (2 k in the usual model), 2 ^ 24 (M + 2) + k h classical oracle calls, and m classical calls
to its problem. The mark o names the problem's own oracle, which is the hash of FIPS 204 for the forger. Of the forger's
two calls, at most one goes to that hash. This is stated before the routines are unrolled, and the usual model has the
count 4 q alone. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (B : QuantumStrongAdversary F T N) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) (Forgery types × Sig) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (2 ^ 24 * (M + 2) + k * h) m
  Row (msis F T N C) false 1 0 ∧ Row (keyed F T N C) false 1 (2 ^ 14 * (M + 2)) ∧ Row (collision F T N C) false 1 0 ∧
  Row (opening F T N C) false 2 1 ∧ Row (circular F T N C) false 2 1 ∧ Row (generator F T N C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F T N C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N C) true 2 0 ∧
  ∀ a k m, (capped (Proof.Solver.served (forger F T N C) B) (fun _ => true) a k m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Solver
end Graupel.Marked
