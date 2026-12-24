import Sylvanite.Spec.Math.Quantum.ThinMore
import Sylvanite.Spec.QuantumTree
import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Math.Quantum.KeyGenAfter
import Sylvanite.Spec.Math.Cost.Law
import Sylvanite.Spec.Lemmas.Math.Final.LengthsMore
/-! The thin extractor of the client proof. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Nizk Quantum Seeding Final Consts
open Sylvanite.Comp hiding pure
variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  {a : ℕ}

/-- `ClientCfg.thin`, under the hypotheses of `Ok.qext`. -/
noncomputable abbrev Nizk.ClientCfg.Ok.thin (_ : c.Ok) (H : Hashes P) (_ : c.Norms num(level))
    (_ : c.k + c.l ≤ a) (pk : c.Picks) : (c.sys H).Thin := c.thin H pk

end Sylvanite
