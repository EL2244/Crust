import Refine.MoulinHelped.Attempts.Proof.Top
import Refine.MoulinHelped.Main
/-! # The bounds on the code, counted in attempts: the theorems -/
namespace Refine.MoulinHelped.Attempts
open Helped.Attempts
theorem transfer : Transfer := transfer_of refines.party
theorem allRead : AllRead := Helped.Attempts.allRead_of refines.party
theorem unforgeable : Unforgeable := Helped.Attempts.unforgeable_of refines.party
theorem fromKeyOnly : FromKeyOnly := Helped.Attempts.fromKeyOnly_of refines.party
theorem met : Met := met_long
end Refine.MoulinHelped.Attempts
