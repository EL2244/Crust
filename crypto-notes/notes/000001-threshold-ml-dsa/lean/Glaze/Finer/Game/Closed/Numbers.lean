import Glaze.Finer.Game.Proof.InNumbers
-- A copy of `Glaze.Game.Closed.Numbers` for cells of 11 bits and more signers.
/-! # Glaze: the bound in numbers -/
namespace Glaze.Game.Closed

theorem inNumbers : InNumbers := Game.inNumbers
theorem onStreams : OnStreams := Game.onStreams

end Glaze.Game.Closed
