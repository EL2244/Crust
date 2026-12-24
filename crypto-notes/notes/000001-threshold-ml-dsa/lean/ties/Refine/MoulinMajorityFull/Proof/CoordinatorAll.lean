import Refine.MoulinMajorityFull.Proof.CoordinatorBothTop
import Refine.MoulinMajorityFull.Proof.CoordinatorDistAhead
import Refine.MoulinMajorityFull.Proof.CoordinatorDistCarry
import Refine.MoulinMajorityFull.Proof.CoordinatorLateTop
import Refine.MoulinMajorityFull.Proof.CoordinatorLifeAll
import Refine.MoulinMajorityFull.Proof.CoordinatorRoundClose
import Refine.MoulinMajorityFull.Proof.ReplayAll
namespace Refine.MoulinMajorityFull.Coordinator
theorem modelled_holds : Modelled := modelled_of (batched_of step forms (loaded_of step forms closes) ending ending_packed)
theorem carries_holds : Carries := carries modelled_holds ahead
end Refine.MoulinMajorityFull.Coordinator
