import Refine.FrazilRobust.Proof.Rebuild.Redraws
import Refine.FrazilRobust.Proof.Rebuild.Nonces
import Refine.FrazilRobust.Proof.Batch
import Refine.FrazilRobust.Proof.Draw
import Refine.FrazilRobust.Proof.Story
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem redraws_holds [Ext] : Redraws := Parts.redraws draws_holds tags_holds
theorem forms_holds : Forms := Parts.forms
theorem reruns_holds [Ext] : Reruns := Parts.reruns programs_holds nonces_holds
end Refine.FrazilRobust.Proof
