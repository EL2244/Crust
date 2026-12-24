import Graupel.Adaptive.Whole.Proof.All
import Graupel.Resets.Proof.BoxShift
import Graupel.Resets.Proof.Clear
import Graupel.Resets.Proof.Corollaries
import Graupel.Resets.Proof.Counts
import Graupel.Resets.Proof.Entered
import Graupel.Resets.Proof.Gates
import Graupel.Resets.Proof.HopAll
import Graupel.Resets.Proof.JoinAll
import Graupel.Resets.Proof.MirrorAll
import Graupel.Resets.Proof.NumJoin
import Graupel.Resets.Proof.Outer
import Graupel.Resets.Proof.WaitAll
/-! # Graupel under copies: all hops -/
namespace Graupel.Resets
open Graupel.Falls
theorem hops : Hops := ⟨outer, mirrors, fronted, imitated, hinted, Wide.entered, Wide.gates Shifted.bound, Wide.seals', Wide.waits,
  Wide.tosses Toss.bound, Wide.pads' Pad.uniform, Wide.joins, Sums.smudged, Sums.paid, Signer.chain⟩
end Graupel.Resets
