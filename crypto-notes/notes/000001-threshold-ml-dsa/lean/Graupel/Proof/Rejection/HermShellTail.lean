import Graupel.Proof.Rejection.HermL5
import Graupel.Proof.Rejection.HermShell
import Graupel.Proof.Rejection.HermTail
import Graupel.Proof.Rejection.HermTailM2

namespace Mldsa.LawG

theorem herm_l5tail : HermSpec.L5Tail := l5tail_of herm_l5 herm_m2tail herm_maxtail herm_m4tail

end Mldsa.LawG
