import Moulin.Proof.Renyi.HermL5
import Moulin.Proof.Renyi.HermShell
import Moulin.Proof.Renyi.HermTail
import Moulin.Proof.Renyi.HermTailM2

namespace Moulin.Proof.Renyi

theorem herm_l5tail : HermSpec.L5Tail := l5tail_of herm_l5 herm_m2tail herm_maxtail herm_m4tail

end Moulin.Proof.Renyi
