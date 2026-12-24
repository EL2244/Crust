import Ml87.Glaze.Groups.Proof.Check.Met
import Ml87.Glaze.Groups.Proof.Check.Meet
-- A copy of `Ml87.Glaze.Joined.Proof.Check.Main` for keys on small groups.
/-! # The claims on the numbers of a row, the list and the key check -/
namespace Glaze.Game.Joined

theorem programmed : Programmed := Check.programmed
theorem checkSound : CheckSound := Check.checkSound
theorem checkShort : CheckShort := Check.checkShort
theorem listSound : ListSound := Check.listSound
theorem testsMet : TestsMet := Check.testsMet
theorem tableFits : TableFits := Check.tableFits
theorem rowsMeet : RowsMeet := Check.rowsMeet
theorem checkDecides : CheckDecides := Check.checkDecides

end Glaze.Game.Joined
