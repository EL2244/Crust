import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Protocol.Headline
import Sylvanite.Spec.Lemmas.Math.Protocol.Observe
import Sylvanite.Proof.Math.Protocol.Dummy
import Sylvanite.Proof.Math.Protocol.Bytes.WirePrf
import Sylvanite.Proof.Math.Nizk.WireLink
/-! The Module-LWE and PRF advantages `assumed` of a suite's reductions, and that `C.hard 1` equals them. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Seeding

set_option maxRecDepth 8000 in
/-- The Module-LWE and PRF advantages of the reductions `C`. -/
protected noncomputable def _root_.Sylvanite.SuiteId.assumed (s : SuiteId) (C : s.suite.Setup) : ℝ≥0∞ :=
  (s.P.m : ℕ) * mlweAdv s.P (cbdElt s.P) (Fin s.P.n) (oneColumn s.P (cbdElt s.P) C.redB)
    + ((s.P.e + 1) * s.P.m : ℕ) * mlweAdv s.P (cbdElt s.P) (Fin s.P.n ⊕ Fin s.P.m) (oneColumn s.P (cbdElt s.P) C.redUV)
    + prfAdv s.P C.redPrf

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.hard (s : SuiteId) (C : s.suite.Setup) : C.hard 1 = s.assumed C := by
  have e : s.suite.η = cbdElt s.P := s.C.eta_law _ (by cases s <;> decide +kernel)
  rw [Setup.hard, e, one_pow, one_mul (prfAdv _ _)]
  rfl

end Sylvanite.Suites
