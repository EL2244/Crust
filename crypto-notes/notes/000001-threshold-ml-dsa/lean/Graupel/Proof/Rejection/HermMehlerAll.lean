import Graupel.Proof.Rejection.HermMehler
import Graupel.Proof.Rejection.HermMehlerF0
import Graupel.Proof.Rejection.HermMehlerPt2

namespace Mldsa.LawG

theorem herm_mehlerint : HermSpec.MehlerInt := mehlerint_of herm_stein herm_polymem
theorem herm_mehlerl2 : HermSpec.MehlerL2 :=
  mehlerl2_of herm_mehler' herm_mehlerint herm_ortho herm_hmem
theorem herm_f0 : HermSpec.F0 :=
  f0_of herm_mehler' herm_mehlerint herm_mehlerl2 herm_mehlerbdd herm_ortho herm_hmem

end Mldsa.LawG
