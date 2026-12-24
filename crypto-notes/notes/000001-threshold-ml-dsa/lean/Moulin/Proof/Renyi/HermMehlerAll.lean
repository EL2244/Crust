import Moulin.Proof.Renyi.HermMehler
import Moulin.Proof.Renyi.HermMehlerF0
import Moulin.Proof.Renyi.HermMehlerPt2

namespace Moulin.Proof.Renyi

theorem herm_mehlerint : HermSpec.MehlerInt := mehlerint_of herm_stein herm_polymem
theorem herm_mehlerl2 : HermSpec.MehlerL2 :=
  mehlerl2_of herm_mehler herm_mehlerint herm_ortho herm_hmem
theorem herm_f0 : HermSpec.F0 :=
  f0_of herm_mehler herm_mehlerint herm_mehlerl2 herm_mehlerbdd herm_ortho herm_hmem

end Moulin.Proof.Renyi
