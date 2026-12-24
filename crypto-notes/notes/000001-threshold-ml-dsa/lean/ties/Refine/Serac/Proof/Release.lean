import Refine.Serac.Proof.Release.Message
import Refine.Serac.Proof.Release.Open
/-! # The claims on the release of the second kind -/
namespace Refine.Serac.Proof
variable [X : serac.Ext]

theorem releases_holds : Releases := Release.send_spec
theorem unlocks_holds : Unlocks := Release.open_spec

end Refine.Serac.Proof
