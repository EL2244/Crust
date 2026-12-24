import Moulin.Proof.Chain.All
import MoulinUnaided.Proof.Box.AlgCover
import MoulinUnaided.Proof.Box.AlgGate
import MoulinUnaided.Proof.Box.BatchLaw
import MoulinUnaided.Proof.Box.EndFound
import MoulinUnaided.Proof.Box.EndPaysAll
import MoulinUnaided.Proof.Box.GateBatch
import MoulinUnaided.Proof.Box.GateHand
import MoulinUnaided.Proof.Box.KeepGate
import MoulinUnaided.Proof.Box.KeepRun
import MoulinUnaided.Proof.Box.KeepWave
import MoulinUnaided.Proof.Box.KeyingLoose
import MoulinUnaided.Proof.Box.KeyingMake
import MoulinUnaided.Proof.Box.NetTop
import MoulinUnaided.Proof.Box.SecretTop
import MoulinUnaided.Proof.Box.WaveCover
import MoulinUnaided.Proof.Signer.G.EndWin
namespace MoulinUnaided.Box
open Common.Hop (tools lasts)
theorem makeHolds : CouplesMake := couplesMake keygenGives wideGives meets
theorem batchHolds : CouplesBatch := couplesBatch batchGives untiedHolds curves inverts
theorem handHolds : CouplesHand := couplesHand reshareGives wideGives curves reads
theorem netHolds : CouplesNet := couplesNet inverts meets shifts
theorem gateKept : KeepsGate := keepsGate reads reduces untiedHolds
theorem netKept : KeepsNet := keepsNet spreads
theorem waveHolds : CouplesWave := couplesWave gates cells spreads coversHold
theorem simulated : Simulated := simulated_of couplesPlain makeHolds batchHolds handHolds netHolds waveHolds gateKept netKept
  keepsWave («until» shifts reads) staysFound pays ends
theorem secret : Secret := secret_of tools lasts (couples_all couplesPlain makeHolds batchHolds handHolds netHolds waveHolds)
  (keeps_all gateKept netKept keepsWave) gateKept.1 («until» shifts reads) staysFound pays Moulin.Proof.Chain.bound_holds
end MoulinUnaided.Box
