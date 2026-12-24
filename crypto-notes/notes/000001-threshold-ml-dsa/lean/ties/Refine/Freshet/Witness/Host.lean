import Refine.Freshet.Witness.Calls
import Refine.Freshet.Witness.Control
import Refine.Freshet.Witness.Host.Run
/-! # A run through the host -/
namespace Refine.Freshet.Code

theorem hostRuns [Lock] : HostRuns := fun S hw c1 c2 =>
  ⟨small_ok c1 c2, lax_calls S, fun C g a _ _ hx hE inj hk => honest_runs hw c1 c2 C g a hx hE inj hk⟩

end Refine.Freshet.Code
