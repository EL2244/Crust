import Moulin.Proof.Renyi.ChaosAlg
import Moulin.Proof.Renyi.ChaosExp
import Moulin.Proof.Renyi.ChaosL2
import Moulin.Proof.Renyi.ChaosL4
import Moulin.Proof.Renyi.ChaosL6
import Moulin.Proof.Renyi.ChaosWick

namespace Moulin.Proof.Renyi

variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem wickS0 : WickS ι := wickS alg
theorem l2S0 : L2S ι := l2S alg (wickS0 ι)
theorem expS0 : ExpS ι := expS (wickS0 ι) (l2S0 ι)
theorem l4S0 : L4S ι := l4S alg (wickS0 ι) (l2S0 ι)
theorem l6S0 : L6S ι := l6S alg (wickS0 ι) (l2S0 ι)

end Moulin.Proof.Renyi
