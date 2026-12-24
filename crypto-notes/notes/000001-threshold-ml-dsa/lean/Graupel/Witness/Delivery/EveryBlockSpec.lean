import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Graupel.Statement.Setup
import Shared.Circuit.Base1Graupel
/-! # Graupel: the hypotheses on the evaluator can be met at full rate

Some evaluator passes every block and is right for nearly all keys. It is no program: it reads the generator's seed, the
signing key and Γ off the table by a search over all keys, and returns the plaintexts in the clear. It shows that the
hypotheses of the claims on signing can hold together with no refusal. It says nothing on how often an
implementation refuses a block. -/
noncomputable section
namespace Graupel.Luck

/-- Some evaluator passes every block, and is right for all keys but a set of chance 2 ^ (-990). -/
def EveryBlock : Prop := ∃ E : Evaluator, (∀ b, E.passes b) ∧ E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike
end Graupel.Luck
