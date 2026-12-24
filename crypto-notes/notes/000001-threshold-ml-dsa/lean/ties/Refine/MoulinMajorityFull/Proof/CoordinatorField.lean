import Refine.MoulinMajorityFull.Proof.Quorum
open MoulinMajority
namespace Refine.MoulinMajorityFull
noncomputable abbrev partiesOn {G : Setup} (t : MoulinMajority.Task G) := sideParties t
end Refine.MoulinMajorityFull
