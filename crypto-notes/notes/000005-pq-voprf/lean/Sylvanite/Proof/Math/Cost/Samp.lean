import Sylvanite.Spec.Math.Cost.Samp
import Sylvanite.Spec.Concrete
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
/-! The law `resample`: uniform streams, each rewritten by `replStrm` to the matching entry of `A`. -/
open Matrix
namespace Sylvanite.Cost
open Params Spec.Sample Sampler

variable {P : Params} (C : Consts P)

noncomputable def resample (A : P.MatA) : PMF (Fin P.n × Fin P.n → Strm C.B) :=
  (PMF.uniformOfFintype (Fin P.n × Fin P.n → Strm C.B)).map fun r ij =>
    replStrm C (A ij.1 ij.2) (r ij)

end Sylvanite.Cost
