import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Ind.ShippedSuites
import Sylvanite.Proof.Math.Sponge.Suites
/-! The claim `client` for each suite. -/
namespace Sylvanite.Headline
open Final Suites Impl Code Ind.Shipped Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.shipped_ind (s : SuiteId) : ShipsRom s.D s.rust.id (s.verifiable = true) s.plain :=
  shipsRom s.shippedPoints (s.spec_blinds _)

protected theorem _root_.Sylvanite.SuiteId.q_shipped_ind (s : SuiteId) (M) : ShipsQrom s.D s.rust.id (s.verifiable = true) s.plain 12 M :=
  shipsQrom s.shippedPoints (s.q_spec_blinds _ M)

end Sylvanite.Headline
