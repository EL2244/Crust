import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Math.Quantum.ChainSuites
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Proof.Math.Quantum.OmuFine
import Sylvanite.Proof.Math.Quantum.ZkSuites
import Sylvanite.Proof.Math.Protocol.Headline
/-!
What the steps from KeyGen to uniform symbols ask of each suite, against quantum forgers.
-/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Quantum

theorem regroup_le {a b c d e f g h n : ℝ≥0∞} (hc : c + f ≤ g / n + h) :
    a + b / n + c + d + e + f ≤ a + (b + g) / n + h + d + e :=
  calc _ = a + b / n + (c + f) + d + e := by ring
    _ ≤ a + b / n + (g / n + h) + d + e := by gcongr
    _ = _ := by rw [ENNReal.add_div]; ring

protected theorem _root_.Sylvanite.SuiteId.rateNums (s : SuiteId) : s.P.keyTries * (s.key.cp + 1) ≤ 2 ^ 41 ∧
    ((s.keyRate : ℕ) / 1000 : ℝ≥0∞) ≠ 0 ∧ s.keyRate ≠ 0 :=
  ⟨by cases s <;> decide +kernel, by cases s <;> simp, by cases s <;> decide⟩

set_option maxRecDepth 8000 in
/-- The simulator and the samplers are those of the classical reductions, for any `B`. -/
protected theorem _root_.Sylvanite.SuiteId.qKeyHyp (s : SuiteId) (B : s.suite.OmuAdv) : QKeyHyp (s.setup B).X (s.setup B).Z (s.setup B).resample
    s.key.cp s.key.cv deltaPk (maskLoss (s.mask / 1000)) (1 + (s.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) :=
  (s.omuHyp _ _).qKey (s.pk_zkFirst _)

end Sylvanite.Suites
