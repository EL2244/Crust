import Gyre.Band.Keyed.Quantum.Stays
import Gyre.Keyed.Quantum.Main
/-! # Wide masks on the typed party against quantum queries: the theorems -/
namespace Gyre.Band.Keyed.Lifted.Main
open Gyre.Keyed.Typed.Lifted

theorem byRules : ByRules := byRules_of splits conceals (scrubs_of Scrub.nearStep Scrub.cleanStep) redraws (follows_of_parts step_parts)
theorem againstQuantum : AgainstQuantum := againstQuantum_of byRules
theorem fromHighBits : FromHighBits := fromHighBits_of byRules
theorem uniformExpand : UniformExpand := uniformExpand_of byRules
theorem staysQuantum : StaysQuantum := Lifted.staysQuantum
theorem asks : Asks := Lifted.asks
theorem joins : Joins := Lifted.joins
theorem joinsHigh : JoinsHigh := joinsHigh_of fromHighBits
end Gyre.Band.Keyed.Lifted.Main
