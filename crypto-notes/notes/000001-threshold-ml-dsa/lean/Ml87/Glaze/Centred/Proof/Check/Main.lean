import Ml87.Glaze.Centred.Proof.Check.Listing
import Ml87.Glaze.Centred.Proof.Check.Meet
import Ml87.Glaze.Centred.Proof.Check.Premises
-- A copy of `Glaze.Centred.Proof.Check.Main` at the constants of ML-DSA-87.
/-! # The claims on the list and the key check -/
namespace Glaze.Game

example : Centred.CheckSound := Centred.checkSound
example : Centred.CheckShort := Centred.checkShort
example : Centred.ListSound := Centred.listSound
example : Centred.WeightsServe := Centred.weightsServe
example : Centred.TableFits := Centred.tableFits
example : Centred.RowsMeet := Centred.rowsMeet
example : Centred.CheckDecides := Centred.checkDecides
theorem Generated.premisesMet : Generated.PremisesMet := Generated.premisesMet_of Centred.checkDecides

end Glaze.Game
