import Rime.Estimates.Witness.Controls.Spec
import Rime.Witness.Live.KeyEval
noncomputable section
namespace Rime.Estimates.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common
attribute [local irreducible] keyCheck gaussianSample
theorem voidRefused : VoidRefused := fun ρ W i E X j v hv hn =>
  decide_eq_false fun h => by
    have := h.1 j
    simp [Masked.estimate, hv, noiseOf, hn] at this
theorem restRefused : RestRefused := fun ρ W i E X S hi hk => decide_eq_false fun h => by simpa [hk] using h.2 S hi
end Rime.Estimates.Control
