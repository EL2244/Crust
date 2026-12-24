import MoulinHelped.Proof.Fast.LinkCore
import MoulinHelped.Proof.Fast.LinkPure
import MoulinHelped.Proof.LinkActAll
import MoulinHelped.Proof.LinkCoreAll
import MoulinHelped.Proof.LinkMachSound
import MoulinHelped.Proof.LinkPureAll
namespace MoulinHelped.Linking
open MoulinHelped.Linking.Keep
theorem Keep.facts : Facts := ⟨readsFun, chainInj, freshly, logs, unnamed, openCalm, pairCalm, inherited, named', stepsEarly shapes,
  stepsLate shapes, startsWave shapes, shapes, padsCalm, stepsShort, startsShort, sealsCalm⟩
theorem kept : Kept := kept_of facts sound
end MoulinHelped.Linking
