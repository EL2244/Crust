import Moulin.Proof.Majority.String.AfterCount
import Moulin.Proof.Majority.String.AfterLaw
import Moulin.Proof.Majority.String.AfterTop
import MoulinUnaided.Proof.Box.All
import MoulinUnaided.Proof.Whole.Channels.PadAll
open MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
namespace MoulinUnaided.Whole.CheckKeys
theorem simulated : Simulated := simulated_of PadLayer.claims.2.2.1 PadLayer.claims.2.2.2 Box.simulated secret.1
theorem claims : Carried ∧ Hidden ∧ Simulated ∧ Passing := ⟨carried, hidden, simulated, passing⟩
end MoulinUnaided.Whole.CheckKeys
