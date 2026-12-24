import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.ThinMore
import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Math.Quantum.KeyGenAfter
import Sylvanite.Spec.Math.Cost.Suites
import Sylvanite.Spec.Lemmas.Math.Final.LazyCosts
import Sylvanite.Spec.Math.Final.LazyNear
import Sylvanite.Spec.QuantumRed
/-! The classical start of the reductions for each suite. -/
namespace Sylvanite.Suites
open Nizk Consts Final Cost

protected noncomputable abbrev _root_.Sylvanite.SuiteId.tryL (s : SuiteId) := tryL (C := s.C) (c := s.cl) (k := s.key) s.bridge ⟨0, by cases s <;> decide⟩

protected noncomputable abbrev _root_.Sylvanite.SuiteId.pubL (s : SuiteId) := pubS (C := s.C) (c := s.cl) (k := s.key) s.bridge
  (s.key.J * (gaussTries * (s.gaussC.length + 1))) (gaussZ s.P.q s.key.J s.gaussC s.gaussB)

end Sylvanite.Suites
