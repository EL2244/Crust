import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Leak.Laws
import Sylvanite.Spec.Math.Quantum.ViaZero
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Lemmas.Math.Final.Kdf
import Sylvanite.Spec.Lemmas.Math.Final.ClientClosed
import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Spec.Math.Quantum.ChainSuites
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Leak.Data
/-! `SuiteId.shows`: what the provers of each suite show. -/
namespace Sylvanite.Suites
open Final Nizk
set_option maxRecDepth 8000

/-- What the provers of the suite show. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.shows (s : SuiteId) := shows s.C.hashes s.cl s.key

end Sylvanite.Suites
