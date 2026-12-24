import MoulinMajority.ToStandard.Proof.Carried
import Fips204.FromKeyOnly
/-! # From the game to the standard's algorithms: the theorems -/
namespace MoulinMajority.ToStandard.Main
theorem forger_calls : ForgerCalls := forgerCalls
theorem unforgeable : Unforgeable := ToStandard.unforgeable Fips204.Main.fromKeyOnly
theorem in_numbers : InNumbers := inNumbers Fips204.Main.keyOnlySize unforgeable
end MoulinMajority.ToStandard.Main
