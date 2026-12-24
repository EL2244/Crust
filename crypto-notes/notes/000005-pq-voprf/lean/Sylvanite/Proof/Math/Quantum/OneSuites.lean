import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Math.Quantum.ChainSuites
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Proof.Math.Quantum.OneFine
import Sylvanite.Proof.Math.Quantum.OmuSuites
/-! For each suite, the client proof's verification costs at most 28 under the weight `hot`. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Seeding Final Quantum

protected theorem _root_.Sylvanite.SuiteId.verify_hot (s : SuiteId) (st K π) : (s.suite.cl.verify st K π).Cost hot 28 :=
  ite_verify_hot _ _ _ (show 2 * (s.cl.μ + 3) + 1 ≤ 28 by cases s <;> decide +kernel)

end Sylvanite.Suites
