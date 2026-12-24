import MoulinUnaided.Refused.Keyed.Proof.Reshares
import MoulinUnaided.Refused.Keyed.First.Proof
/-! # The theorems for the win that a missing key does not void -/
namespace MoulinUnaided.Refused.Keyed
theorem kept : Active.Keyed.Kept := Active.Keyed.kept
theorem counts : Active.Keyed.Counts := Active.Keyed.counts
theorem exchanges : Active.Keyed.Exchanges := Active.Keyed.exchanges
theorem figure : Active.Keyed.Figure := Active.Keyed.figure
theorem keys_first : KeysFirst.Keyed.Figure := KeysFirst.Keyed.figure
theorem passes : Active.Keyed.Passes := Active.Keyed.passes
theorem passes_first : Active.Keyed.PassesFirst := Active.Keyed.passes_first
theorem reshares : Active.Keyed.Reshares := Active.Keyed.Moving.reshares
end MoulinUnaided.Refused.Keyed
