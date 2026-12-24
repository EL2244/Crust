import Quantum.Proof.ChainUnderClaims
import Quantum.Statement.Closer
import Quantum.Statement.HideForms
import Quantum.Statement.Logged
import Quantum.Statement.Looks
import Quantum.Statement.SmallRangeDepth
import Quantum.Statement.Tell
import Shared.Circuit.Base1Graupel
namespace Quantum
def AllClaims'' : Prop :=
  (Real ∧ Formed ∧ UsualCaps ∧ Shadow ∧ Framed ∧ Unroll ∧ Rational ∧ Builds ∧ Closer) ∧
  (Counts ∧ Logged ∧ Under ∧ CutOff) ∧
  (HideBy ∧ HideOn ∧ HidePlayer ∧ HideStems ∧ FlaggedHide ∧ SearchRule ∧ SquaredRule ∧ OpensRule ∧ TellsRule) ∧
  (ReprogramRule ∧ ReprogramManyRule ∧ SmallRangeRule ∧ SmallRangeDepthRule) ∧
  (CollideRule ∧ HashChainRule ∧ ClosedChainRule ∧ CollideUnder ∧ HashChainUnder ∧ ClosedChainUnder ∧ CollideLooks ∧ HashChainLooks ∧ ClosedChainLooks)
end Quantum
