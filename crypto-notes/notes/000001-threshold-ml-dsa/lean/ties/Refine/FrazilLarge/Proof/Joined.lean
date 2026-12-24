import Refine.FrazilLarge.Statement.Joined
import Refine.FrazilLarge.Proof.Joined.Holders
import Refine.FrazilLarge.Proof.Joined.Makers
import Refine.FrazilLarge.Proof.Joined.Plans.Claims
import Refine.FrazilLarge.Proof.Joined.Desks
namespace Refine.FrazilLarge.Joined

theorem plans_holds : Plans := Plans.plans
theorem accepts_holds : Accepts := Plans.accepts
theorem holders_holds [X : frazil.Ext] : Holders := holders plans_holds
theorem desks_holds [X : frazil.Ext] : Desks := desks plans_holds
theorem makers_holds : Makers := makers plans_holds

end Refine.FrazilLarge.Joined
