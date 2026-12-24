import Ml87.Glaze.Joined.Proof.Check.Met
import Ml87.Glaze.Joined.Proof.Check.Meet
-- A copy of `Glaze.Joined.Proof.Check.Main` at the constants of ML-DSA-87.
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
