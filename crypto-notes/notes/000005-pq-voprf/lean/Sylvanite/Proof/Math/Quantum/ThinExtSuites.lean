import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.ThinExt
import Sylvanite.Proof.Math.Quantum.ThinInst
/-! The thin extractor of the client proof as an online extractor, for each suite. -/
namespace Sylvanite
open Nizk Quantum

theorem Nizk.ClientCfg.thin_fin {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    (c : ClientCfg P K) (H : Hashes P) (pk : c.Picks) (st k W w)
    (e : (c.thin H pk).fin st k W = some w) : w.Short k st.h st.ct := by
  simp only [ClientCfg.thin] at e
  split_ifs at e with h
  cases e; exact h

namespace Suites
set_option maxRecDepth 8000
variable {Q₂ Y : Type} (R₂ : Q₂ → Type) [DecidableEq Q₂] [∀ q, Fintype (R₂ q)]
  [∀ q, Nonempty (R₂ q)] (RY : Y → Type)

protected theorem _root_.Sylvanite.SuiteId.thin_sound (s : SuiteId) (pk) : ProofSys.QExt.Sound (P := s.suite.cl)
    (ProofSys.Thin.qext (P := s.suite.cl) Y (s.cl.thin s.C.hashes pk) R₂ RY)
    s.suite.RelCl (dl192 (2 * (s.cl.μ + 3) + 1) s.cl.cv) (cm384 s.cl.cv) :=
  ProofSys.Thin.qext_sound _ (s.clOk.thin_implements _ s.clNorms s.numA.thr (by cases s <;> decide +kernel) pk _ _)
    (s.qextSound R₂ RY pk) (s.cl.thin_fin _ pk)

end Suites
end Sylvanite
