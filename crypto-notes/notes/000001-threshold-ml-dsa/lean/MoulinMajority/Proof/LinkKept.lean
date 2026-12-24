import MoulinMajority.Proof.LinkActAll
import MoulinMajority.Proof.LinkCoreAll
import MoulinMajority.Proof.LinkMachSound
import MoulinMajority.Proof.LinkPureAll
namespace MoulinMajority.Linking
open MoulinMajority.Linking.Keep
theorem Keep.facts : Facts := ⟨readsFun, chainInj, freshly, logs, unnamed, openCalm, pairCalm, inherited, named', stepsEarly shapes,
  stepsLate shapes, startsWave shapes, shapes⟩
theorem kept : Kept := kept_of facts sound
end MoulinMajority.Linking
