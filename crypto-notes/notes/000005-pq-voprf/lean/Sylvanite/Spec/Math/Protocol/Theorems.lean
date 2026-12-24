import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Protocol.Closed
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
import Sylvanite.Spec.Math.Privacy.Suites
/-!
For each suite: one over the proved success rate of a KeyGen attempt, the tables from which the reductions start, and
the reductions' data for an adversary.
-/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts

/-- One over the proved success rate of a KeyGen attempt; `keyRate` is in thousandths. -/
protected abbrev _root_.Sylvanite.SuiteId.factor (s : SuiteId) : ℚ := 1000 / s.keyRate
/-- The tables from which the reductions start: those before KeyGen's first successful attempt. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.start (s : SuiteId) : PMF s.suite.Logs := s.suite.startLogs s.P.keyTries s.suite.noLogs

/-- The reductions' data for adversary `A`. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.setup (s : SuiteId) (A : s.suite.OmuAdv) (DL : PMF s.suite.Logs := s.start) : s.suite.Setup :=
  s.C.setup s.clOk s.clNorms s.keyOk A DL

end Sylvanite.Suites
