import Rime.Reasons.Proof.All
import Rime.Reasons.Statement.Shake.Shown
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Bound
open Rime.Shake.Fully
namespace Shown
theorem full_le : Full := fun ρ hρ W C' ld y fit ok x k weak v N hx hk w hw A pos b n =>
  ((Reasons.claims.1.2.2.2.2.1.1 ρ hρ W C' ld y fit ok .named x k weak v N trivial hx hk).2 w hw).2.2 A ⟨pos, b⟩ n
end Shown
end Rime.Shake
