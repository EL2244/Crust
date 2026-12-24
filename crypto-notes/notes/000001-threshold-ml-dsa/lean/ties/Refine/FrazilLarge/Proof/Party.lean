import Refine.FrazilLarge.Proof.Party.New
import Refine.FrazilLarge.Proof.Party.Rounds
import Refine.FrazilLarge.Proof.Party.Sign
import Refine.FrazilLarge.Proof.Party.Take
/-! # The claims on party.rs -/
namespace Refine.FrazilLarge.Holder

theorem starts_holds [X : frazil.Ext] : Starts := starts_of
theorem joins_holds [X : frazil.Ext] : Joins := joins
theorem rounds_holds [X : frazil.Ext] : Rounds := rounds
theorem takes_holds : Takes := takes
theorem signing_holds [X : frazil.Ext] : Signing := signing

end Refine.FrazilLarge.Holder
