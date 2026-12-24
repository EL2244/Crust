import RimeCapped.Witness.Small
import RimeCapped.Witness.Honest
import RimeCapped.Witness.Apart
import RimeCapped.Witness.Names
import RimeCapped.Witness.Steers
import RimeCapped.Witness.Twice
import RimeCapped.Witness.Ledger
import RimeCapped.Witness.Shared
import RimeCapped.Witness.Met
/-! # Witnesses and controls for Rime under two counts -/
namespace RimeCapped.Witness
theorem samplers : Wit.Samplers := Wit.samplers
theorem smallFits : Wit.SmallFits := Wit.smallFits
theorem tied : Wit.Tied := Wit.tied
theorem sums : Wit.Sums := Wit.sums
theorem passes : Wit.Passes := Wit.passes
theorem agrees : Wit.Agrees := Wit.agrees
theorem signs : Wit.Signs := Wit.signs
theorem wins : Wit.Wins := Wit.wins
theorem apart : Wit.Apart := Wit.apart
theorem names : Wit.Names := Wit.names
theorem steers : Wit.Steers := Wit.steers
theorem twice : Wit.Twice := Wit.twice
theorem overdrawn : Wit.Overdrawn := Wit.overdrawn
theorem reached : Wit.Reached := Wit.reached'
theorem shared : Wit.Shared := Wit.shared
theorem met : Wit.Met := Wit.met
end RimeCapped.Witness
