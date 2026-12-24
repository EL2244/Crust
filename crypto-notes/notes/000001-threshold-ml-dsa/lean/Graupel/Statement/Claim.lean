import Common.Hardness
import Graupel.Statement.Reductions.Forger
import Graupel.Statement.Reductions.Rows
open Graupel.Reductions
/-! # Graupel: the reductions, and the claim of unforgeability

The claim is in the random oracle model. A trusted dealer makes the key, fewer than T parties are corrupt from the start,
and honest parties run at most 2 ^ 64 blocks and 2 ^ 60 attempts. The one premise that names no problem is E.Correct ε. An
evaluator that passes no block meets it, so the claim also holds for a scheme that never signs, and it gives no rate of
signing. A message counts as signed once it is opened (first online round). Costs says what the reductions ask of their
problems, and which work of theirs no claim counts. All honest parties run the one evaluator E, but each forms
the encryptions of v and of 1 - b and the products with the lock secrets by fixed functions of its own. E.Correct bounds
the errors of all these builds. Builds that differ in the blocks, in c s1 or in the samplers lie outside the model.

The layers lie under Reductions, and a reader may take them from the adversary down. toPrf and toCollision (Outer) play
the whole game. toWide (Thin) splits requests into single attempts. control (Control) does the honest parties' public
work, and toHanded (Imitate) answers their steps on secrets from sums over honest parties. toHeld (Handed) takes out the
stored shares, and toSign (Held) passes to one ideal signer (IdealSigner). toOpening and toCircular (Rows) embed the
table. toCore and toInner (SignSolvers) make the table uniform and the blocks fresh, and toBlocks (SignTable) embeds the
generator. toLock (SignLock) with Lock.reduction (LockHides) embeds the lock, and toForger (Forger) simulates all
attempts with no key. The layers from control to toSign also hold steps of resharing, which this game never calls. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Closed)
open Graupel.Proof.Two
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-! ## The reductions
Each is a chain of layers around the adversary, which it runs once. -/
/-- The adversary against the game in which one ideal party answers for all honest parties. -/
def central := Up.Held.caller (rosters E T N C) caps 0 ((toHanded (rosters E T N C) (links F T N C) caps _).run
  ((Reductions.control (rosters E T N C) (links F T N C) caps _).run ((toWide F T N C).run A)))
/-- The same, once the table is uniform. -/
def tableless := (toCore engine.toEngine).run (central F T N C A)
/-- The same, once the blocks are fresh as well. -/
def freshBlocks := toInner.run (tableless F T N C A)
/-- The advantage against the PRF of the reduction that plays the game with its count at the given moment. -/
def advPrf (moment : Moment) : ℝ := advantage (prf F) ((toPrf F T N moment C).run A ())
/-- The chance that the reduction finds a collision of the hash. -/
def advCollision : ℝ := collision F ((toCollision F T N C).run A ())
/-- The advantage against ring-LWE under the opening key. -/
def advOpening : ℝ := advantage openingLwe (toOpening.run (central F T N C A) ())
/-- The advantage against circular security of the evaluation key. -/
def advCircular : ℝ := advantage circular (toCircular.run (central F T N C A) ())
/-- The advantage against the generator. -/
def advGenerator : ℝ := advantage generator ((toBlocks caps engine).run (tableless F T N C A) ())
/-- The sum of five advantages against the lock's module-LWE, one for each lock secret. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
  ((toLock caps engine).run (freshBlocks F T N C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key of which the forger sees all of t. -/
def advForgery : ℝ := World.rom.nma65 true ((toForger caps engine).run (freshBlocks F T N C A))

/-! ## The bound -/
/-- A makes at most qH oracle calls and sends at most M messages. -/
def Bounded (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M
/-- The count n that the bound's term on oracle calls reads, for qH calls of the adversary and M messages. It is a figure
of the proof. Costs counts the calls of the reductions. -/
def calls (qH M : ℕ) : ℝ := 2 * qH + 2 ^ 21 * M + 2 ^ 66
/-- The price of the rejection test and of the key test, where core is the term on ML-DSA's own unforgeability. -/
def rejection (core : ℝ) : ℝ :=
  2 ^ (0.1151 : ℝ) * (2 ^ (0.0001 : ℝ) / keyTestRate * core) ^ (449 / 450 : ℝ) + 2 ^ (-136.6 : ℝ)
/-- The bound for n oracle calls. machinery sums the terms on the lattice problems of the evaluation and the lock. The
constants are fixed at the caps on blocks and attempts. So the bound is never under ε + 2 ^ (-136.6), also for an
adversary that asks for no signature. At the circuit's ε = 2 ^ (-130.91), which is shown for alike builds (and
with 2 ^ (-1248) + δ more for builds whose products lie within 2 ^ (-108) of the true ones outside a chance δ, where δ = 2 ^ (-1248) for one written other
product, in Witness/Builds/RoundingSpec), the floor is near 2 ^ (-131), and the claim shows no
more than about 131 bits (Witness.BoundSpec has the figures). -/
def bound (n ε outer machinery core : ℝ) : ℝ :=
  outer + ε + (1.048 * (machinery + n / 2 ^ 255 + rejection core)) ^ (4095 / 4096 : ℝ)
/-- Unforgeability against a classical adversary in the random oracle model, for a dealt key, fewer than T corrupt
parties and an evaluator that is right for all keys but a set of chance ε. A forgery counts on a message that is not
opened (first online round): no request for it was opened by all its honest signers on one view. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  forge F T N .opened C A ≤ bound (calls qH M) ε (advPrf F T N C A .opened + advCollision F T N C A)
    (advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLock F T N C A)
    (advForgery F T N C A)
end Graupel
