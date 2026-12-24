import Graupel.Adaptive.Whole.Proof.BoxGate
import Graupel.Adaptive.Whole.Proof.BoxPad
import Graupel.Adaptive.Whole.Proof.BoxToss
import Graupel.Adaptive.Whole.Proof.GatesTop
import Graupel.Adaptive.Whole.Proof.HopAll
import Graupel.Adaptive.Whole.Proof.JoinAll
import Graupel.Adaptive.Whole.Proof.MirrorAll
import Graupel.Adaptive.Whole.Proof.SignChain
import Graupel.Adaptive.Whole.Proof.SumAll
import Graupel.Adaptive.Whole.Proof.WaitAll
/-! # Graupel under adaptive corruption: all hops -/
namespace Graupel.Falls
theorem hops : Hops := ⟨mirrors, fronted, imitated, hinted, Wide.keys, Wide.gates Gate.bound, Wide.seals', Wide.waits,
  Wide.tosses Toss.bound, Wide.pads' Pad.uniform, Wide.joins, Sums.smudged, Sums.paid, Signer.chain⟩
end Graupel.Falls
