import Refine.FrazilRobust.Proof.Draw.Items
import Refine.FrazilRobust.Proof.Draw.Response
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem draws_holds [Ext] : Draws := Values.items_spec
theorem responds_holds : Responds := Values.response_spec
theorem placesJoined_holds : PlacesJoined := Values.places_joined
end Refine.FrazilRobust.Proof
