import Moulin.IdealSigner.Statement.Masks
import Moulin.IdealSigner.Statement.Shake
import Moulin.IdealSigner.Statement.Stock
/-! # The claims on the ideal signer, for the four-round form

`Statement/Released` and `Statement/ReleasedSteps` state other forms apart, each with tops of its own where
it is proved. -/
namespace Moulin.IdealSigner
/-- A list of separate claims: the bound for classical and for quantum adversaries, its numbers, the cost of the solvers, the
step to the parties' sampler, the steps to the standard's game, and the form with ExpandA from SHAKE128. The last one joins
the sampler and new messages, and it does not join the numbers or the standard's game. -/
def Claim : Prop := Classical ∧ Quantum ∧ Positive ∧ Figure ∧ Cheap ∧ Masks ∧ ToStock ∧ AtStock ∧ Shake.Classical ∧ Shake.Quantum ∧
  Shake.Cheap
end Moulin.IdealSigner
