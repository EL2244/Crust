import Sylvanite.Proof.Math.Cost.StrictMain
import Sylvanite.Proof.Math.Cost.StrictIopInst
/-! The hypothesis `StrictHyp` of the strict forger holds for the client proof of SPEC 7. -/
open ENNReal
namespace Sylvanite.Consts
open Nizk
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} (k : KeyCfg P)

theorem strictHyp (ok : c.Ok) (hN : c.logN < 32) :
    Cost.StrictHyp (C.extractor c k) (C.staged k ok hN).star c.extFirst (2 * (c.μ + 3) + 3 + 1)
      fun qH qE => qE * ((c.l * (c.logN + 1) * (2 * qH + 1) : ℕ) / 2 ^ num(digestBits)) :=
  (C.staged k ok hN).strictHyp

end Sylvanite.Consts
