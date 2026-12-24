import Model.S2.Join
import Model.S2.Real
import Model.S2.Count
import Model.S2.Kem
import Model.S2.Draw
import Model.S2.Pub
import Model.S2.Link
import Model.S2.Sim
import Model.S2.Calls
import Model.S2.Above
import Model.S2.Emb
import Model.S2.Early
namespace E2E.S2
open E2E.RO

theorem hops (K : Kem1) : Hops K :=
  ⟨hopRealQ K, hopCountQ K, hopDrawQ K, hopKemQ K, hopPubQ K, hopLinkQ K, hopSimQ K, above K,
   fun _ => hopEarlyG K, fun _ => TR.hopNoCut K⟩

end E2E.S2
