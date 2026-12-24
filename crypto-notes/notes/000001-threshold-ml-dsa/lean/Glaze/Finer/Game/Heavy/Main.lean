import Glaze.Finer.Game.Proof.Heavy.Top
-- A copy of `Glaze.Game.Heavy.Main` for cells of 11 bits and more signers.
/-! # Glaze: the program for heavy draws -/
namespace Glaze.Game.Heavy

theorem serves : Serves := serves'
theorem accepts : Accepts := accepts'
theorem tolerates : Tolerates := tolerates'
theorem specifies : Specifies := specifies'
theorem specifiesNear : SpecifiesNear := specifiesNear'
theorem plainFails : PlainFails := plainFails'

end Glaze.Game.Heavy
