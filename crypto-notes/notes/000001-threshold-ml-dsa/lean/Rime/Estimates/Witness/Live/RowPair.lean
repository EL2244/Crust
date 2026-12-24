import Rime.Estimates.Witness.Live.Row
import Rime.Estimates.Witness.Live.World
namespace Rime.Estimates.Live
open Rime.Lemmas.Sampler
set_option maxRecDepth 100000
theorem row_pair₁ : Peak row.u1 (ladder row.u1 1) 1 ∧ Peak row.u1 (ladder row.u1 1) (big row) := by decide +kernel
theorem row_pair₂ : Peak row.u2 (ladder row.u2 1) 1 ∧ Peak row.u2 (ladder row.u2 1) (big row) := by decide +kernel
end Rime.Estimates.Live
