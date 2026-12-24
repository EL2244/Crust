import Sylvanite.Spec.Math.Protocol.ConcreteLaws
import Sylvanite.Proof.Math.Protocol.ConcreteGauss
import Sylvanite.Proof.Math.Protocol.ConcreteBeta
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Protocol.Honest
/-! The sampler hypotheses of the privacy and correctness theorems, for the concrete samplers. -/
open scoped ENNReal
namespace Sylvanite.Consts
open Privacy Sample Spec.Sample

variable {P : Params} (C : Consts P)

variable {C} (N : Proofs P C.hashes)

theorem samplers (h : C.BlindFits) :
    Samplers (C.suite N) (width C.ladβ / 2 ^ C.κβ) (width C.ladR) (width C.ladW) (P.ctr C.κβ)
      (P.G * gaussUnits C.ladW (P.m * P.N) / 2 ^ 116)
      ((P.G * (P.e + 1) * cosetUnits C.ladβ (P.m * P.N) : ℕ) / 2 ^ 116)
      (P.G * gaussUnits C.ladR (P.n * P.N) / 2 ^ 116) :=
  ⟨Dw_close N h.w, C.beta_close N h.β h.βB, Dr_close N h.r, De_close N h.r⟩

end Sylvanite.Consts
