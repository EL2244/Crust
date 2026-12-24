import Quantum.Statement.Built
import Quantum.Statement.Closer
import Quantum.Statement.Logged
import Quantum.Statement.Looks
import Quantum.Statement.SmallRangeDepth
import Ml87.Quantum.Statement.HideForms
import Ml87.Quantum.Statement.Squared
import Ml87.Quantum.Statement.Tell
-- A copy of `Quantum.Statement.All` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The claims on the model of quantum adversaries and on the rules, as one proposition -/
namespace Quantum
def AllClaims : Prop :=
  (Real ∧ Formed ∧ UsualCaps ∧ Shadow ∧ Framed ∧ Unroll ∧ Rational ∧ Builds ∧ Closer) ∧
  (Counts ∧ Logged ∧ Under ∧ CutOff) ∧
  (HideBy ∧ HideOn ∧ HidePlayer ∧ HideStems ∧ FlaggedHide ∧ SearchRule ∧ SquaredRule ∧ OpensRule ∧ TellsRule) ∧
  (ReprogramRule ∧ ReprogramManyRule ∧ SmallRangeRule ∧ SmallRangeDepthRule) ∧
  (CollideRule ∧ HashChainRule ∧ ClosedChainRule ∧ CollideUnder ∧ CollideLooks ∧ HashChainLooks ∧ ClosedChainLooks)
end Quantum
