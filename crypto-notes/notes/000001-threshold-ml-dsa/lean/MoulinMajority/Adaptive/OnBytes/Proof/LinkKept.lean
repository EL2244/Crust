-- Counterpart under static corruption: `MoulinMajority.Proof.LinkKept`.
import MoulinMajority.Adaptive.OnBytes.Proof.LinkActAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkCoreAll
import MoulinMajority.Adaptive.OnBytes.Proof.LinkMachSound
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPureAll
namespace MoulinMajority.Adaptive.OnBytes.Linking
open MoulinMajority.Adaptive.OnBytes.Linking.Keep
theorem Keep.facts : Facts := ⟨readsFun, chainInj, freshly, logs, unnamed, openCalm, pairCalm, inherited, named', stepsEarly shapes,
  stepsLate shapes, startsWave shapes, shapes⟩
theorem kept : Kept := kept_of facts sound
end MoulinMajority.Adaptive.OnBytes.Linking
