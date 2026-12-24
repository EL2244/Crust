import MoulinCores.Proof.Engine.LateLeftNoise
import MoulinCores.Proof.Engine.LateLeftKept

/-! # Streams and noise are drawn late on the left side -/
namespace MoulinCores.Run
variable [Draws]

theorem stepNoise : StepNoise := stepNoise_of LateLeft.keeps fun _ _ _ _ _ t => LateLeft.tied_first t
theorem stepLeft : StepLeft := stepLeft_of stepNoise stepStreams

end MoulinCores.Run
