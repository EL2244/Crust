import RimeEarned.Witness.Credits
import RimeEarned.Witness.PlaysAny
import RimeEarned.Witness.Rows
import RimeEarned.Witness.Free
import RimeEarned.Witness.Needed
/-! # Witnesses and controls for Rime with earned responses -/
namespace RimeEarned.Witness
theorem reached : Wit.Reached := Wit.reached
theorem passed : Wit.Passed := Wit.passed
theorem plays : Wit.Plays := Wit.plays
theorem playsAny : Wit.PlaysAny := Wit.playsAny
theorem wins : Wit.Wins := Wit.wins
theorem rowsLive : Wit.RowsLive := Wit.rowsLive
theorem bareFits : Wit.BareFits := Wit.bareFits
theorem nineFits : Wit.NineFits := Wit.nineFits
theorem sevenFits : Wit.SevenFits := Wit.sevenFits
theorem freeFits : Wit.FreeFits := Wit.freeFits
theorem needed : Wit.Needed := Wit.needed
end RimeEarned.Witness
