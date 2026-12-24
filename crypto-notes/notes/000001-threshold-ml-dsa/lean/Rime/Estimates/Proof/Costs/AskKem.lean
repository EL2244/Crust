import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Tools.BoxSpec
import Shared.Circuit.Base1
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common
variable {G : Setting}
variable (i₀ : Fin G.W.qRun)
def isDec : Pairing G.W.kem (Fin G.W.qRun) → Bool | .dec n _ => n = i₀ | _ => false
end Rime.Estimates.Costs
