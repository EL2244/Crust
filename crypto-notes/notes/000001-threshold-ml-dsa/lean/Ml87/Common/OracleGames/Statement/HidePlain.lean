import Common.OracleGames.Statement.HideStems
import Common.Prog
import Ml87.Common.Dist
import Ml87.Common.Tools.Mean
-- A copy of `Common.OracleGames.Statement.HidePlain` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The value of a program against a handler with a state -/
noncomputable section
open Classical
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}
namespace Common
namespace Join
/-- The value of a program against the handler h from the state s, with the pay g on its result and last state. -/
def value (h : (x : Q) → σ → PMF (R x × σ)) (g : α → σ → ℝ≥0∞) : Prog Q R α → σ → ℝ≥0∞
  | .ret a, s => g a s
  | .draw p k, s => mean p fun b => value h g (k b) s
  | .ask x k, s => mean (h x s) fun r => value h g (k r.1) r.2
end Join
end Common
namespace Common.Ahead

/-- The value of a program against the handler h, with the pay g on its result and last state. -/
abbrev val (h : (x : Q) → σ → R x × σ) (g : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) : ℝ≥0∞ :=
  Join.value (fun x s => PMF.pure (h x s)) g p s
end Common.Ahead
