import Graupel.Statement.Claim
import Graupel.Statement.LockTies
/-! # Graupel: the lock in the bound on forgery

The claims of `Graupel/Statement/LockHides` hold for each setting that fits. This file ties them to the bound on forgery.
The bound uses `lockSetting` and not `Lock.pick`, so the claims of `LockTies` on `pick` are not the ones that it reads.

The four facts that `LockHides` takes as given are met by earlier steps of the bound's proof. The
terms that pay for them are listed as a guide, read by hand from the order of the proof's steps.
The rows of the lock secrets are uniform: `advOpening`. Errors and shares are simulated: `ε`, the factor 1.048 and the
exponent 4095/4096. `H` is programmed at the 16 offsets: the term `n / 2 ^ 255`. Each attempt gets one lock: `advPrf` and
`advCollision`, with the rules of the protocol. No claim here states these steps one by one.

The claims count oracle calls alone. Work and memory are not counted: each reduction draws about `2 ^ 91.7` values over
`2 ^ 60` attempts, and keeps about `2 ^ 94.8` bits that a quantum form reads in superposition. -/
noncomputable section
namespace Graupel
open Classical Finset Common Common.Threshold

/-- The setting of the lock's game that the reductions of the bound use. It differs from `Lock.pick`: with each challenge
the caller hands over the values that it has written into `H`, the block, the signing key and `Γ`, so the caller fixes what
the choice sees. Its oracles (`Base`) are defined in `Graupel/Statement/Reductions`. -/
abbrev lockSetting : Lock.Setting := Proof.Sign.setup caps engine.toEngine
set_option exponentiation.threshold 600 in
/-- The setting fits, so the claims on the lock apply to it, and the term `advLock` of the bound is the sum of the five
advantages that they name, for the caller that runs the adversary on fresh blocks. -/
def LockUse : Prop := lockSetting.Fits ∧ ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N),
  advLock F T N C A = Lock.advantages lockSetting ((Reductions.toLock caps engine).run (freshBlocks F T N C A))
/-- At this setting each of the five reductions has the form that `Common.Hop.Reduction` turns into a quantum algorithm of
the usual model: it answers an oracle call from its programmed matrices or by one call, makes at most 16 oracle calls in
each step, besides the requests for samples that `Lock.Cost` bounds, keeps at most `16 * 2 ^ 60` families in all, and has
uniform private oracles. The quantum algorithm still has these private random oracles, and the cost of simulating them is
not stated. -/
def LockReduces : Prop := ∀ m : Fin 5, Hop.Reduction (Lock.reduction lockSetting m) Lock.Call.isOracle (fun _ => false)
  (Lock.reduction lockSetting m).run (·.2.2) (fun T => {k | T k ≠ none}.encard ≤ (16 * lockSetting.cap : ℕ))
  (Lock.answering lockSetting) [Out, Proof.Sign.Fine, LockMatrix] 1 16 2
end Graupel
