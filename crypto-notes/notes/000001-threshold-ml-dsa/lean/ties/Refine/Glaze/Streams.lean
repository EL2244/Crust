import Refine.Glaze.Proof.Game.Fair
import Refine.Glaze.Proof.Game.Counts
/-! # The top of the join between the code's streams and those of the game -/
namespace Refine.Glaze
theorem onStreams : Play.OnStreams := ⟨Play.fair, Play.typed, Play.reading, Play.counts⟩
end Refine.Glaze
