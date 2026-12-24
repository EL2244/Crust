import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.LazySuites
/-! `Data.Secure` for the suites. -/
namespace Sylvanite.Suites
open Final
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.secure (s : SuiteId) {Leak} (f : ℕ → Leak) :
    s.D.Secure f ((s.D.spec.mapLeak f).play s.D.good Rom) s.numbers :=
  Secure.mapLeak f (s.lazier.secure_own s.secure₀)

end Sylvanite.Suites
