import Refine.AllLive.Proof.All
import Refine.AllLive.Proof.Bodies
import Refine.AllLive.Proof.Game.Asked
import Refine.AllLive.Proof.Game.Quantum
import Refine.AllLive.Proof.Honest.Sums
import Refine.AllLive.Proof.Honest.Signs
import Refine.AllLive.Proof.Link.Desk
/-! # The tops of the tie of all-live -/
namespace AllLive.Tie
theorem refines : Claim := ⟨refines_calls, steers, combines⟩
theorem wraps : Wraps := Link.wraps_calls
theorem hashes : Bodies := bodies_compute
theorem carried : Carried := carried_of refines_calls
theorem asked : Asked := asked_of refines_calls
theorem secure : Secure := secure_of carried
theorem secureQuantum : SecureQuantum := secureQuantum_of carried
theorem withNumbers : WithNumbers := withNumbers_of carried
theorem askedNumbers : AskedNumbers := askedNumbers_of asked withNumbers
theorem accepted : Accepted := accepted_of refines
theorem agrees : Standard := standard_agrees
theorem verifies : Verifies := verifies_of refines hashes
theorem correct : Correct := ⟨sums_of refines_calls, rounds, signs, valid⟩
end AllLive.Tie
