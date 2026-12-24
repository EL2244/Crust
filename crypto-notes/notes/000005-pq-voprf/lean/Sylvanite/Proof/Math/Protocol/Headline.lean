import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Protocol.HeadlineNum
/-! Every suite meets the numeric side conditions `OmuNums` of the closed form of unforgeability. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Seeding

protected theorem _root_.Sylvanite.SuiteId.nums (s : SuiteId) : s.suite.OmuNums s.factor (s.mask / 1000) s.K s.cl.cv := by
  constructor <;> (cases s <;> decide +kernel)

end Sylvanite.Suites
