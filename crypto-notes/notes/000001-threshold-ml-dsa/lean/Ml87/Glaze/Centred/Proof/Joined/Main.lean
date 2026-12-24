import Ml87.Glaze.Centred.Proof.Joined.Join
import Ml87.Glaze.Centred.Proof.Engined.Main
import Ml87.Glaze.Centred.Proof.Check.Table
import Ml87.Glaze.Centred.Game.Fixed.Series
import Ml87.Glaze.Centred.Game.Heavy.Main
import Ml87.Glaze.Centred.Proof.Service.Main
import Ml87.Glaze.Centred.Proof.Shifted.Main
import Ml87.Glaze.Centred.Proof.Redrawn.Main
import Ml87.Glaze.Centred.Proof.Names.Top
import Ml87.Glaze.Centred.Proof.Check.Listing
import Ml87.Glaze.Centred.Proof.Seeds.Main
import Ml87.Glaze.Centred.Proof.Plants.Main
-- A copy of `Glaze.Centred.Proof.Joined.Main` at the constants of ML-DSA-87.
/-! # The centred row under a generated key: the theorems -/
namespace Glaze.Game.Generated.Main

theorem unforged : Unforged := unforged_of served_eq provides plants Generated.picks namesShifted redrawnShifted Ml87.Glaze.Centred.shifted Fixed.Main.priced
theorem onMessages : Engined.OnMessages := Engined.onMessages_of oneSecret Engined.toCoins unforged
theorem noClause : Engined.NoClause := Engined.noClause_of oneSecret Engined.toCoins allNames unforged
theorem closed : Engined.Closed :=
  Engined.closed_of oneSecret Engined.toCoins unforged Centred.listSound Centred.weightsServe Heavy.specifies Fixed.Main.codeMeets
theorem inNumbers : Engined.InNumbers := Engined.inNumbers_of oneSecret Engined.toCoins unforged Centred.listSound Centred.weightsServe
  Heavy.specifies Fixed.Main.codeMeets OnEngine.Main.smallTerms OnEngine.Main.wireSmallTerms

end Glaze.Game.Generated.Main
