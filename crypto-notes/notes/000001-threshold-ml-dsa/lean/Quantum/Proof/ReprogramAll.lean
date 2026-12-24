import Quantum.Proof.ReprogramTop
import Quantum.Witness.ReprogramCalls
import Quantum.Witness.ReprogramGain
import Quantum.Witness.ReprogramDepth
/-! # The rules Reprogram and ReprogramMany for quantum adversaries, with their witnesses and controls -/
namespace Quantum
theorem reprogram_all : ReprogramRule ∧ ReprogramManyRule ∧ ReprogramWit.Gains ∧ ReprogramWit.GainsFresh ∧ ReprogramWit.NeedsClassical ∧ ReprogramWit.NeedsDepth :=
  ⟨reprogramRule, reprogramManyRule, ReprogramWit.gains, ReprogramWit.gainsFresh, ReprogramWit.needsClassical, ReprogramWit.needsDepth⟩
end Quantum
