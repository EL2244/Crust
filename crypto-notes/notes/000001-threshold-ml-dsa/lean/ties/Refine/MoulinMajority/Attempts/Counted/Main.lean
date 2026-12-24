import Refine.MoulinMajority.Attempts.Counted.Proof
import Refine.MoulinMajority.Attempts.Main
import MoulinMajority.Counted.Proof.KeyOnly.All
/-! # The bounds on the code, at counted programs: the theorems -/
namespace Refine.MoulinMajority.Attempts.Counted
theorem bounds : Bounds := bounds_of transfer _root_.MoulinMajority.Counted.Forgery.Numbers.claims _root_.MoulinMajority.Counted.KeyOnly.claims
theorem met : Met := met_of _root_.MoulinMajority.Counted.Forgery.Numbers.claims _root_.MoulinMajority.Counted.KeyOnly.met
theorem voids : Voids := voids_holds
end Refine.MoulinMajority.Attempts.Counted
