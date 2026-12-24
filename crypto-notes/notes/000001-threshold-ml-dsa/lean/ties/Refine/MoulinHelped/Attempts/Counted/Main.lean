import Refine.MoulinHelped.Attempts.Counted.Proof
import Refine.MoulinHelped.Attempts.Main
import MoulinHelped.Counted.Proof.KeyOnly.All
/-! # The bounds on the code, at counted programs: the theorems -/
namespace Refine.MoulinHelped.Attempts.Counted
theorem bounds : Bounds := bounds_of transfer _root_.MoulinHelped.Counted.Forgery.Numbers.claims _root_.MoulinHelped.Counted.KeyOnly.claims
theorem met : Met := met_of _root_.MoulinHelped.Counted.Forgery.Numbers.claims _root_.MoulinHelped.Counted.KeyOnly.met
end Refine.MoulinHelped.Attempts.Counted
