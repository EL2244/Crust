import Moulin.Proof.Majority.Roster.HalfCount
import Moulin.Proof.Majority.Roster.HalfTop
import MoulinUnaided.Proof.Box.All
import MoulinUnaided.Proof.Whole.Channels.PadAll
open MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
namespace Moulin.Proof.Half
theorem simulated : Simulated := simulated_of MoulinUnaided.Whole.PadLayer.claims.2.2.1 MoulinUnaided.Whole.PadLayer.claims.2.2.2 MoulinUnaided.Box.simulated secret.1
theorem claims : Claims := ⟨hidden, simulated, passing, meets⟩
end Moulin.Proof.Half
