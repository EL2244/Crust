import Sylvanite.Spec.Uc.QMixInside
import Sylvanite.Spec.Math.Quantum.ZkOneSuites
import Sylvanite.Spec.Math.Final.Setting
/-! The simulator code `twoCode` that programs two entries. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model

/-- The simulator that programs two entries. -/
noncomputable def twoCode {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] [Fintype K]
    {c : Nizk.ClientCfg P K} (ok : c.Ok) (H : Hashes P) : (ok.sim (H := H)).Code :=
  open Classical in fun st key x z => ((c.tail H).iop.comap (·, key)).two st x (c.fake (st, key) x z)

end Sylvanite.Final.Uc
