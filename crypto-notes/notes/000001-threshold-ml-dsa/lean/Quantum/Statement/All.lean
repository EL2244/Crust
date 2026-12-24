import Quantum.Statement.Built
import Quantum.Statement.Closer
import Quantum.Statement.Logged
import Quantum.Statement.Looks
import Quantum.Statement.SmallRangeDepth
import Quantum.Statement.HideForms
import Quantum.Statement.Squared
import Quantum.Statement.Tell
/-! # The claims on the model of quantum adversaries and on the rules, as one proposition -/
namespace Quantum
def AllClaims : Prop :=
  (Real ∧ Formed ∧ UsualCaps ∧ Shadow ∧ Framed ∧ Unroll ∧ Rational ∧ Builds ∧ Closer) ∧
  (Counts ∧ Logged ∧ Under ∧ CutOff) ∧
  (HideBy ∧ HideOn ∧ HidePlayer ∧ HideStems ∧ FlaggedHide ∧ SearchRule ∧ SquaredRule ∧ OpensRule ∧ TellsRule) ∧
  (ReprogramRule ∧ ReprogramManyRule ∧ SmallRangeRule ∧ SmallRangeDepthRule) ∧
  (CollideRule ∧ HashChainRule ∧ ClosedChainRule ∧ CollideUnder ∧ CollideLooks ∧ HashChainLooks ∧ ClosedChainLooks)
end Quantum
