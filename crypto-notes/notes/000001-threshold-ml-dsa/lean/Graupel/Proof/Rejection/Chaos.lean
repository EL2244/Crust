import Graupel.Proof.Rejection.ChaosAlg
import Graupel.Proof.Rejection.ChaosExp
import Graupel.Proof.Rejection.ChaosL2
import Graupel.Proof.Rejection.ChaosL4
import Graupel.Proof.Rejection.ChaosL6
import Graupel.Proof.Rejection.ChaosWick

namespace Mldsa.LawG

variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem wickS0 : WickS ι := wickS alg
theorem l2S0 : L2S ι := l2S alg (wickS0 ι)
theorem expS0 : ExpS ι := expS (wickS0 ι) (l2S0 ι)
theorem l4S0 : L4S ι := l4S alg (wickS0 ι) (l2S0 ι)
theorem l6S0 : L6S ι := l6S alg (wickS0 ι) (l2S0 ι)

end Mldsa.LawG
