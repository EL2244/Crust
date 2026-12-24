import Rime.BoundSessions.Proof.Game.Sessions.Down
import Rime.BoundSessions.Proof.Sessions.SharePlan
import Rime.Proof.Claims
/-! # Bound sessions: the price of the check on zero outputs -/
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

export Rime.Model (Drawless Face.Steady Counts.Under Sound Tests.Ok Wired wire)

/-- The price of a zero output at a pad, an opening or the stream of a box, among the calls of honest code. -/
def zero (W : World ρ.n) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 1 (calls (setting ρ W) (Share.work ρ) N) (1 / 2 ^ 256))

end Rime.BoundSessions.Model
