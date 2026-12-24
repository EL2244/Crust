import Glaze.Game.Quantum.At228.Proof.Whole
import Glaze.Game.Proof.Figures.All
import Glaze.Game.Proof.Figures.Reading
import Glaze.Game.Quantum.At228.Argument.Main
import Glaze.Game.Pool.Main
import Glaze.Game.Quantum.At228.Proof.Argument.Sides
import Glaze.Game.Quantum.At228.Engine.Main
import Glaze.Game.Quantum.At228.Seeded.Main
import Pingo.Scores.Twist.Main
import Glaze.Game.Whole.Main
/-! # Glaze: the layers and the figures, joined -/
namespace Glaze.Game.At228.Whole

theorem unforgeable : Unforgeable := unforgeable_of arguesClassical realizes Qty.figured Qty.reading
theorem printed : Printed := printed_of unforgeable
theorem printedContinuous : PrintedContinuous := printedContinuous_of wholeToContinuous Qty.figured Qty.reading
theorem printedSeeded : PrintedSeeded := printedSeeded_of printed seedsClassical Pingo.Scores.specNearHaar
theorem seeded : SeededToKeyOnly := seededJoin (Argument.wholeToKeyOnly_of arguesClassical poolToKeyOnly)
theorem onEngine : OnEngine.Secure := OnEngine.Main.join unforgeable
theorem onWire : OnWire.Secure := OnEngine.Main.wireJoin unforgeable

end Glaze.Game.At228.Whole
