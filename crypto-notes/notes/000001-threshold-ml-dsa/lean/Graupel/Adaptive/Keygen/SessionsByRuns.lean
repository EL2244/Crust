import Graupel.Adaptive.Keygen.Sessions
import Graupel.Adaptive.Keygen.Proof.ManyRounds.ByRuns
/-! # Many key generations on real messages with secret tags: the theorems -/
namespace Graupel.Adaptive.Keygen.SessionsByRuns
open ManyRounds
theorem uncaps : ByRuns.Uncaps := ByRuns.uncaps
theorem filters : ByRuns.Filters := ByRuns.filters
theorem unforgeable : ByRuns.Holds Net.plain := ByRuns.holds_of Sessions.unforgeable
theorem from_standard : ByRuns.FromStandard := ByRuns.fromStandard_of Sessions.from_standard
end Graupel.Adaptive.Keygen.SessionsByRuns
