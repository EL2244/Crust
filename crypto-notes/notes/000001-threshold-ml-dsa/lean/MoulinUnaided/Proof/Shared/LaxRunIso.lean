import MoulinUnaided.Proof.Shared.LaxPlan
import MoulinUnaided.Proof.Shared.RunIso
namespace MoulinUnaided.Engine.Shared.Lax
theorem isolates : Isolates := fun _ _ _ ν _ _ 𝒜 _ event h => isolates_core ν 𝒜 event h.2.1 h.2.2.1
end MoulinUnaided.Engine.Shared.Lax
