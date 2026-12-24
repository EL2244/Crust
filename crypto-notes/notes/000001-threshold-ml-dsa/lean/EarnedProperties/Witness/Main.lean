import EarnedProperties.Witness.FallsRows
import EarnedProperties.Witness.Copies
import EarnedProperties.Witness.Ledger
/-! # Witnesses and controls for falls, copies and the ledger -/
namespace EarnedProperties.Witness
theorem fallsWin : Wit.FallsWin := Wit.fallsWin
theorem fallShows : Wit.FallShows := Wit.fallShows
theorem fallsPlay : Wit.FallsPlay := Wit.fallsPlay
theorem fallsWinAny : Wit.FallsWinAny := Wit.fallsWinAny
theorem fallShowsAny : Wit.FallShowsAny := Wit.fallShowsAny
theorem fallsPlayAny : Wit.FallsPlayAny := Wit.fallsPlayAny
theorem fallsLive : Wit.FallsLive := Wit.fallsLive
theorem copied : Wit.Copied := Wit.copied
theorem filled : Wit.Filled := Wit.filled
theorem unkept : Wit.Unkept := Wit.unkept
end EarnedProperties.Witness
