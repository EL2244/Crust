import Ml87.Quantum.Proof.SearchTop
import Ml87.Quantum.Proof.SquaredTop
import Quantum.Witness.HideRelay
import Ml87.Common.OracleGames.Proof.CoinCountPure
import Quantum.Statement.Rules
import Ml87.Common.OracleGames.Statement.TellBoth
import Ml87.Quantum.Proof.HideTop
import Common.Oracle
import Common.Prog
import Common.Laws
import Quantum.Witness.OpensCrossRows
import Ml87.Quantum.Proof.SquaredStem
import Ml87.Quantum.Statement.Tell
import Quantum.Proof.BaseMean
import Ml87.Common.Dist
import Ml87.Common.Tools.Mean
import Ml87.Quantum.Witness.OpensGame
import Quantum.Witness.HideMore
import Quantum.Proof.BaseFormTop
import Ml87.Quantum.Proof.SquaredCore
import Ml87.Quantum.Proof.OpensGameTie
import Ml87.Quantum.Proof.OpensGameRule
import Ml87.Quantum.Proof.OpensTop
-- A copy of `Quantum.Proof.HideAll` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Hide, Search, Squared and Opens for quantum adversaries, with their witnesses and controls -/
namespace Quantum
theorem hiding_rules : HideBy ∧ HideOn ∧ HidePlayer ∧ HideStems ∧ FlaggedHide ∧ SearchRule ∧ SquaredRule :=
  ⟨hideBy, hideOn, hidePlayer, hideStems, flaggedHide, searchRule, squaredRule⟩
theorem telling_rules : OpensRule ∧ TellsRule := ⟨opens_all.1, opens_all.2.1⟩
end Quantum
