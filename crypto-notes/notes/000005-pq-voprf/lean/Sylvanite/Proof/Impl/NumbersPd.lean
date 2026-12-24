import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.NumbersJson
import Sylvanite.Proof.Math.Fips202.Fast
/-! The parameter digest of each Rust suite is SHAKE256 of its constants. -/
open sylvanite_core
namespace Sylvanite.Impl.Numbers

set_option maxHeartbeats 1000000 in
protected theorem _root_.Sylvanite.SuiteId.pd (s : SuiteId) : PdOk s.rust := by
  rw [PdOk, digestOf, Fips202.Fast.shake256_eq _ (by decide)]; cases s <;> decide +kernel

end Sylvanite.Impl.Numbers
