import Moulin.Proof.Signer.U.GEndAll
import Moulin.Proof.Signer.U.GLinkAll
import MoulinUnaided.Proof.Box.All
namespace Moulin.Proof.FirmUp
open Common.Hop (tools lasts)
open MoulinUnaided.Box (couplesPlain makeHolds batchHolds handHolds netHolds waveHolds gateKept netKept keepsWave staysFound pays)
theorem simulated : Simulated := joined couplesPlain makeHolds batchHolds handHolds netHolds waveHolds gateKept netKept
  keepsWave staysFound pays marginal plain untilU End.steps foundWins
end Moulin.Proof.FirmUp
