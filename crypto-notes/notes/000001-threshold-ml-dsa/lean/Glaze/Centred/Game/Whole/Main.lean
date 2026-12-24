import Glaze.Centred.Game.Proof.Whole
import Glaze.Centred.Game.Proof.Figures.All
import Glaze.Centred.Game.Proof.Figures.Reading
import Glaze.Centred.Game.Grid.Main
import Glaze.Centred.Game.Engine.Main
import Glaze.Centred.Game.Seeded.Main
import Glaze.Centred.Pingo.Scores.Proof.Twist.Top
-- A copy of `Glaze.Game.Whole.Main` for lists of rows, files and three widths.
/-! # Glaze: the layers and the figures, joined -/
namespace Glaze.Game.Whole

theorem unforgeable : Unforgeable := unforgeable_of argues realizes Qty.figured Qty.reading
theorem printed : Printed := printed_of unforgeable
theorem printedSeeded : PrintedSeeded := printedSeeded_of printed seeds Pingo.Scores.specNearHaar
theorem seeded : SeededToKeyOnly := seededJoin (Argument.wholeToKeyOnly_of argues poolToKeyOnly)
theorem onEngine : OnEngine.Secure := OnEngine.Main.join unforgeable
theorem onWire : OnWire.Secure := OnEngine.Main.wireJoin unforgeable
theorem nearHaarTame : NearHaarTame := Game.nearHaarTame

end Glaze.Game.Whole
