import Common.Hardness
import Graupel.Flat.Statement.Reductions.Forger
import Graupel.Flat.Statement.Reductions.Steps
import Graupel.Statement.Claim
/-! # Flat Graupel: the reductions, and the claim of unforgeability

The claim is a bound on forgery for a dealt key, static corruption of fewer than T parties and a
classical adversary in the random oracle model. It ends in key-only forgery, and Corollaries has the forms with
LWE, MLWE and SelfTargetMSIS. A message counts as signed once an attempt on it is released (see Game). The one premise
that names no problem is E.Correct ε. An evaluator that passes no block meets it, so the claim gives no rate of signing.
Each reduction runs E. No instance in Lean joins the premise, a signature and a bound with content. The figure 2 ^ (-130.9) for ε is that of the
base circuit, and with it the claim shows no more than about 131 bits.

The constants are 1.005 (smudging), 1.04 (a false key), 2 ^ 0.1151 and 2 ^ (-136.6) (the rejection test, where each attempt is priced as a block), and n / 2 ^
317. The claim does not cover the count at the opening with no factor 2 ^ 1.21, the tampered
output of key generation, resharing, strong or one-more unforgeability, or quantum calls.

The layers lie under Reductions, and a reader may take them from the adversary down. toPrf and toCollision (Outer) play
the whole game. toSteps and toSums (Steps) run the parties with no secret, and toSigner (Sums) passes to one ideal
signer (Signer). toOpening, toCircular and toBlocks (Table) embed the rows and the generator, and toCore and toInner
(Table) make the table uniform and the blocks fresh. toLast, toLock and toUnlock
(Lock) embed the lock secrets and the unlock key, and toForger (Forger) simulates all attempts with no key. toKey (Key)
serves only the form that takes the step to MLWE first (AsWritten in Corollaries). Flat/Main has the top theorems.
Proof/Top proves the hops, from which Proof/Costs/Join derives Unforgeable and Proof/Written/All derives AsWritten. Proof/Costs/All proves Costs, and
Proof/Rejects/Corollaries derives the other forms from Unforgeable and Costs. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold
open Graupel.Flat.Signer
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

set_option exponentiation.threshold 400

instance : NeZero caps.tries := ⟨by decide⟩
/-! ## The reductions
Each is a chain of layers around the adversary, which it runs once. -/
/-- The adversary against one ideal signer. -/
def central := (Sums.toSigner E caps T C F.name).run ((toSums F C).run ((toSteps F T N C).run A))
/-- The same, once the table is uniform. -/
def tableless := (toCore F.name).run (central F T N C A)
/-- The same, once the blocks are fresh as well. -/
def freshBlocks := toInner.run (tableless F T N C A)
def advPrf : ℝ := advantage (prf F) ((toPrf F T N C).run A ())
def advCollision : ℝ := collision F ((toCollision F T N C).run A ())
def advOpening : ℝ := advantage openingLwe ((Signer.toOpening caps F.name).run (central F T N C A) ())
def advCircular : ℝ := advantage circular ((Signer.toCircular caps F.name).run (central F T N C A) ())
def advGenerator : ℝ := advantage generator ((toBlocks caps).run (tableless F T N C A) ())
/-- The advantage against the problem of the last lock secret. -/
def advLast : ℝ := advantage lastLwe ((toLast caps).run (freshBlocks F T N C A) ())
/-- The sum of four advantages against the lock's module-LWE, for the secrets g₀ to g₃. -/
def advLock : ℝ := ∑ m : Fin 4, advantage lockLwe ((Lock.reduction (setting caps) m.castSucc).run
  ((toLock caps).run (freshBlocks F T N C A)) ())
/-- The advantage against module-LWE on the unlock key. -/
def advUnlock : ℝ := advantage unlockLwe ((toUnlock caps).run (freshBlocks F T N C A) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key of which the forger sees all of t. -/
def advForgery : ℝ := World.rom.nma65 true ((Signer.toForger caps).run (freshBlocks F T N C A))
/-- The terms on the lattice problems. The unlock key's term has the factor 2 ^ 60, the cap on attempts, also for an
adversary that prepares few. -/
def machinery : ℝ := advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLast F T N C A +
  advLock F T N C A + 2 ^ 60 * advUnlock F T N C A

/-! ## The bound -/
/-- A makes at most qH oracle calls and sends at most M messages. -/
def Bounded (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M
/-- The count n that the terms on oracle calls read. It is a figure of the proof. Costs counts the calls of the reductions. -/
def calls (qH M : ℕ) : ℝ := qH + 2 ^ 13 * M + 2 ^ 67
/-- The bound for n oracle calls. The inner power is the price of the value that a false key opens. rejection core is the
base's price of the rejection test and the key test, 2 ^ 0.1151 (2 ^ 0.0001 core / keyTestRate) ^ (449 / 450) +
2 ^ (-136.6). The constants are fixed at caps (2 ^ 64 blocks, 2 ^ 60 attempts and the grid 2 ^ (-400)), so the bound is
never under ε + 2 ^ (-136.5). -/
def bound (n ε outer machinery core : ℝ) : ℝ := outer + ε +
  (1.005 * (machinery + n ^ 2 / 2 ^ 511 + n / 2 ^ 317 + (1.04 * rejection core) ^ (4095 / 4096 : ℝ))) ^ (4095 / 4096 : ℝ)
/-- Unforgeability at the release. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  forge F T N C A ≤ bound (calls qH M) ε (advPrf F T N C A + advCollision F T N C A) (machinery F T N C A)
    (2 ^ (1.21 : ℝ) * advForgery F T N C A)
end Graupel.Flat
