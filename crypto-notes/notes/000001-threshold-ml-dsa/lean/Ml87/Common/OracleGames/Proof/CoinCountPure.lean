import Ml87.Common.OracleGames.Statement.HidePlain
import Common.Prog
import Ml87.Common.Dist
import Ml87.Common.Tools.Mean
-- A copy of `Common.OracleGames.Proof.CoinCountPure` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The imports of the original: the cut leaves no declaration in this file -/

noncomputable section
namespace Common.Join
open Function
open scoped ENNReal Classical

variable {Q α σ σ' ι : Type} {R : Q → Type}

section One
variable {h : (x : Q) → σ → PMF (R x × σ)} {g : α → σ → ℝ≥0∞} {μ : σ → ℝ≥0∞}

end One

variable {h : (x : Q) → σ → PMF (R x × σ)} {g : α → σ → ℝ≥0∞} {h' : (x : Q) → σ' → PMF (R x × σ')}
  {g' : α → σ' → ℝ≥0∞}

end Common.Join
