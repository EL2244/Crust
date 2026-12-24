import Ml87.Glaze.Centred.Game.Proof.Whole
import Ml87.Glaze.Centred.Game.Proof.Figures.All
import Ml87.Glaze.Centred.Game.Proof.Figures.Reading
import Ml87.Glaze.Centred.Game.Grid.Main
import Ml87.Glaze.Centred.Game.Engine.Main
import Ml87.Glaze.Centred.Game.Seeded.Main
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
-- A copy of `Glaze.Centred.Game.Whole.Main` at the constants of ML-DSA-87.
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
