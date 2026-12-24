import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Idle
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.KemIdle
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Relays
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Row
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Taken
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Twin
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Unpriced
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Whole
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Wide
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Won
/-! # The witnesses for the counted claims on bytes -/
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness.Top
theorem met : Met := Witness.met
theorem met_wide : MetWide := Witness.met_wide
theorem apart : Apart := Witness.apart
theorem sizes : Sizes := Witness.sizes
theorem parsed : Parsed := Witness.parsed
theorem taken : Taken := Witness.taken
theorem chunks : Chunks := Witness.chunks
theorem shows : Shows := Witness.shows
theorem whole : Whole := Witness.whole shows
theorem twin : Twin := twin_holds chunks whole
theorem wins : Wins := Witness.wins
theorem scan_fails : ScanFails := Witness.scan_fails
theorem walk_fails : WalkFails := Witness.walk_fails
theorem row : Row := Witness.row
theorem walk_in_row : WalkInRow := Witness.walk_in_row
theorem log_fails : LogFails := Witness.log_fails
theorem log_row : LogRow := Witness.log_row
theorem idle_fails : IdleFails := Witness.idle_fails
theorem relays : Relays := Witness.relays
theorem unpriced : Unpriced := Witness.unpriced
theorem all_follow : AllFollow := Witness.all_follow
theorem kem_idle_fails : KemIdleFails := Witness.kem_idle_fails
end MoulinMajority.Adaptive.OnBytes.Counted.Witness.Top
