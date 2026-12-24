import Rime.Estimates.Repair.Proof.Forgery.Face
import Rime.Estimates.Repair.Proof.Forgery.Lift
import Rime.Estimates.Repair.Proof.Forgery.MoveAll
import Rime.Estimates.Repair.Proof.Forgery.Same
import Rime.Estimates.Repair.Proof.Forgery.Top
namespace Rime.Estimates.Repair.Model
theorem ties : Ties := ⟨same, steadies, renamed, relayed, least⟩
/-- The claims on the forgery game with keys from seeds and repair. -/
theorem claims : Claims := ⟨ties, (throughs ties).1, (throughs ties).2, hosts, lifts⟩
end Rime.Estimates.Repair.Model
