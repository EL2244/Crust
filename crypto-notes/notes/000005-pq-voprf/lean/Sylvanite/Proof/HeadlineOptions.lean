import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Final.OptionsSuites
import Sylvanite.Proof.Math.Final.SecureSuites
/-! Steps towards the claims of Challenge/Code.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.options (s : SuiteId) : Code.AllOptions s.D s.rust.id :=
  Code.allOptions (fun O h => @SuiteId.code O h s _) fun o O h => @SuiteId.with O h s _ o

end Sylvanite.Headline
