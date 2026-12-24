import Refine.Frazil.Statement.Options
import Refine.Frazil.Proof.Options.Cuts
import Refine.Frazil.Proof.Options.Levered
import Refine.Frazil.Proof.Options.Opens
import Refine.Frazil.Proof.Options.Tags
/-! # Honest holders under the sealed form and the levers -/
noncomputable section
namespace Refine.Frazil.Honest

theorem tags_holds : Tags := tags_hold
theorem opens_holds : Opens := opens_hold
theorem cuts_holds : Cuts := cuts_hold
theorem levered_holds : Levered := levered_values

end Refine.Frazil.Honest
