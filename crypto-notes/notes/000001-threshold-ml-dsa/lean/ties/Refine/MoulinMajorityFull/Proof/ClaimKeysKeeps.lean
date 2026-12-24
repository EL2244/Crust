import Refine.MoulinMajorityFull.Proof.ClaimKeepsAll
import Refine.MoulinMajorityFull.Proof.ClaimKeysVerdict
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type}

theorem keeps_lostKeys (k : Kit G) (N : ℕ) (pq : QParts B W) (r : Rest) (M : ℕ) (hG : G.Ok) (hk : k.Ok)
    (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N (finEnd (G := G))) outEnd) (fun g o w => LostKeys k g o w) :=
  keeps_partyQCombined k N pq r M hG hk hkt hw64 hpq hR fun _ _ _ _ _ a ht hs hl => win_oneK ht hs a hl
end Refine.MoulinMajorityFull
