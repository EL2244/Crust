import Glaze.Game.Proof.Whole
import Glaze.Game.Proof.Figures.All
import Glaze.Game.Proof.Figures.Reading
import Glaze.Game.Argument.Main
import Glaze.Game.Pool.Main
import Glaze.Game.Proof.Argument.Sides
import Glaze.Game.Engine.Main
import Glaze.Game.Seeded.Main
import Pingo.Scores.Twist.Main
/-! # Glaze: the layers and the figures, joined -/
namespace Glaze.Game.Whole

theorem unforgeable : Unforgeable := unforgeable_of argues realizes Qty.figured Qty.reading
theorem printed : Printed := printed_of unforgeable
theorem printedContinuous : PrintedContinuous := printedContinuous_of wholeToContinuous Qty.figured Qty.reading
theorem endsLinked : EndsLinked := Game.endsLinked
theorem printedSeeded : PrintedSeeded := printedSeeded_of printed seeds Pingo.Scores.specNearHaar
theorem seeded : SeededToKeyOnly := seededJoin (Argument.wholeToKeyOnly_of argues poolToKeyOnly)
theorem onEngine : OnEngine.Secure := OnEngine.Main.join unforgeable
theorem onWire : OnWire.Secure := OnEngine.Main.wireJoin unforgeable
theorem nearHaarTame : NearHaarTame := Game.nearHaarTame

end Glaze.Game.Whole
