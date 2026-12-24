import Glaze.Centred.Proof.Check.Listing
import Glaze.Centred.Proof.Check.Meet
import Glaze.Centred.Proof.Check.Premises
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
