import Rime.Estimates.Witness.Live.Row
import Rime.Estimates.Witness.Live.World
namespace Rime.Estimates.Live
open Rime.Lemmas.Sampler
set_option maxRecDepth 100000
theorem row_own₁ : ∀ o ∈ row.own, Peak o.1 (ladder o.1 1) 1 ∧ Peak o.1 (ladder o.1 1) (big row) := by decide +kernel
theorem row_own₂ : ∀ o ∈ row.own, Peak o.2.1 (ladder o.2.1 1) 1 ∧ Peak o.2.1 (ladder o.2.1 1) (big row) := by decide +kernel
end Rime.Estimates.Live
