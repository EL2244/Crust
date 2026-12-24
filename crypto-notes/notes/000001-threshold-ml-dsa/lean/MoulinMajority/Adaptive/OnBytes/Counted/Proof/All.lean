import MoulinMajority.Adaptive.Counted.Proof.All
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Acts
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsLaw
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Answer
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ChunkLaw
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ChunkRoute
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Lent
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayLawOnce
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayTop
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopEnd
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopRows
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Vault
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Wire
/-! # The steps of the proof, put together -/
namespace MoulinMajority.Adaptive.OnBytes.Code
open Adaptive.Code (aided patches deltaPlain deltaPacked shift tables repadded holds rerounded relate handOver without)

theorem acts (G : Setup) : ActCert (G := G) := let k : Adaptive.Code.Kit G := ⟨⟩
  actCert (aided k) (Adaptive.Code.moves k) (patches k (deltaPlain k) (deltaPacked k) (shift k tables) (repadded tables (holds k))
    (Adaptive.Code.passed k) (rerounded tables (holds k) (Adaptive.Code.passed k)) (relate k tables) (handOver k)) (without k) (Adaptive.Code.ends k)
theorem claims : Counted.Numbers.Claims := ⟨fun G k D x pre S h =>
  (programs (fun _ => wireCert) (fun _ k => vaultCert k true) (fun _ => Relay.relayCert) acts (fun _ => Adaptive.Code.bookCert _) cellRoutes
    (fun _ => Adaptive.Code.lower _) lent (fun _ => Adaptive.Code.bottoms _) (fun _ => Adaptive.Code.probes _) (fun _ => relayLaw) (fun _ => onceLaw)
    (fun _ => chunkLaw) (fun _ => actsLaw) (fun _ => counts) queries (by unfold More; decide +kernel) G k D x pre S h).imp fun F f y η A a =>
      ⟨(f y η A a).1, (f y η A a).2, bounded G k x y η _ _ F A pre S h.2.1 a (f y η A a).2⟩, Counted.Numbers.rows⟩
end MoulinMajority.Adaptive.OnBytes.Code
