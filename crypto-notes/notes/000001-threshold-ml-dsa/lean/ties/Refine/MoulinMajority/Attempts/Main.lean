import Refine.MoulinMajority.Attempts.Proof.Top
import Refine.MoulinMajority.Main
/-! # The bounds on the code, counted in attempts: the theorems -/
namespace Refine.MoulinMajority.Attempts
open Moulin.Attempts
theorem transfer : Transfer := transfer_of refines.party
theorem allRead : AllRead := Moulin.Attempts.allRead_of refines.party
theorem unforgeable : Unforgeable := Moulin.Attempts.unforgeable_of refines.party
theorem fromKeyOnly : FromKeyOnly := Moulin.Attempts.fromKeyOnly_of refines.party
theorem met : Met := met_long
end Refine.MoulinMajority.Attempts
