import Glaze.Centred.Proof.Joined.Join
import Glaze.Centred.Proof.Plants.Main
import Glaze.Centred.Proof.Engined.Main
import Glaze.Centred.Proof.Seeds.Main
import Glaze.Centred.Proof.Service.Main
import Glaze.Centred.Proof.Shifted.Main
import Glaze.Centred.Proof.Redrawn.Main
import Glaze.Centred.Proof.Names.Top
import Glaze.Centred.Proof.Check.Listing
import Glaze.Centred.Proof.Check.Table
import Glaze.Centred.Game.Fixed.Series
import Glaze.Centred.Game.Heavy.Main
/-! # The centred row under a generated key: the theorems -/
namespace Glaze.Game.Generated.Main

theorem unforged : Unforged := unforged_of served_eq provides plants Generated.picks namesShifted redrawnShifted Glaze.Centred.shifted Fixed.Main.priced
theorem onMessages : Engined.OnMessages := Engined.onMessages_of oneSecret Engined.toCoins unforged
theorem noClause : Engined.NoClause := Engined.noClause_of oneSecret Engined.toCoins allNames unforged
theorem closed : Engined.Closed :=
  Engined.closed_of oneSecret Engined.toCoins unforged Centred.listSound Centred.weightsServe Heavy.specifies Fixed.Main.codeMeets
theorem inNumbers : Engined.InNumbers := Engined.inNumbers_of oneSecret Engined.toCoins unforged Centred.listSound Centred.weightsServe
  Heavy.specifies Fixed.Main.codeMeets OnEngine.Main.smallTerms OnEngine.Main.wireSmallTerms

end Glaze.Game.Generated.Main
