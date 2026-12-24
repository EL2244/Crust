import MoulinUnaided.Refused.Wide.Proof
/-! # The theorems on counts and premises at `2^190` calls -/
namespace MoulinUnaided.Refused.Wide
theorem counts : Active.Wide.Counted := Active.Wide.counted
theorem keys_first_counts : Active.Wide.CountedFirst := Active.Wide.countedFirst
theorem beyond : Active.Wide.Beyond := Active.Wide.beyond
theorem line : Active.Wide.Line := Active.Wide.line
end MoulinUnaided.Refused.Wide
