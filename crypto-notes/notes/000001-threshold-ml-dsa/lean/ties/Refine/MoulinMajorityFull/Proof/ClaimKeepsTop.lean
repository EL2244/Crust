import Refine.MoulinMajorityFull.Proof.ClaimCombinedTop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsAll
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type}

theorem keeps_lostCombined (k : Kit G) (N : ℕ) (pq : QParts B W) (r : Rest) (M : ℕ) (hG : G.Ok) (hk : k.Ok)
    (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    (hwinOne : ∀ d n hist w t a, Tied k N finEnd outEnd (lost 0) (Tables.of k r d) pq n hist w t →
      Side k N finEnd outEnd (lost 0) pq (Tables.of k r d) w t →
      Lost k (Tables.of k r d) a w → (besideFedCombined k (relayPlain k N finEnd) outEnd).won (Tables.of k r d) a t) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N (finEnd (G := G))) outEnd) (fun g o w => Lost k g o w) :=
  keeps_partyQCombined k N pq r M hG hk hkt hw64 hpq hR hwinOne
end Refine.MoulinMajorityFull
