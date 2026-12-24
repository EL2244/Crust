-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKept`.
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkCore
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPure
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCoreAll
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachSound
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureAll
namespace MoulinHelped.Adaptive.OnBytes.Linking
open MoulinHelped.Adaptive.OnBytes.Linking.Keep
theorem Keep.facts : Facts := ⟨readsFun, chainInj, freshly, logs, unnamed, openCalm, pairCalm, inherited, named', stepsEarly shapes,
  stepsLate shapes, startsWave shapes, shapes, padsCalm, stepsShort, startsShort, sealsCalm⟩
theorem kept : Kept := kept_of facts sound
end MoulinHelped.Adaptive.OnBytes.Linking
