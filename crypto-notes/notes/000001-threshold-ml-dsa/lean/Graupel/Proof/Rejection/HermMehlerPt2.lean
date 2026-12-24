import Graupel.Proof.Rejection.HermMehlerPt
import Graupel.Proof.Rejection.HermOrthGen

namespace Mldsa.LawG

theorem herm_mehler' : HermSpec.Mehler' := mehler_of' herm_wick' herm_genc'

end Mldsa.LawG
