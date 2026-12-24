import Sylvanite.Spec.Lemmas.Math.Protocol.Decrypt
/-! The largest error that compression adds, and the bounds on the client's samplers that leave room below `q / 2`. -/
open Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg
namespace Params
variable {P : Params}

/-- The largest error that compression to `D` bits adds. -/
def compErr (P : Params) (D : ℕ) : ℕ := (P.q + 2 ^ D) / 2 ^ (D + 1)

end Params

namespace Suite
open Params
variable {S : Suite}

/-- The client's samplers are bounded, and the bounds leave room below `q / 2`, also after `t` times the
rounding error of `cv` is added to `w`. -/
structure Bounded (S : Suite) (wMax βMax : ℕ) : Prop where
  w : ∀ w ∈ S.Dw.support, ∀ γ i k, |coeff (w γ i) k| ≤ wMax
  β : ∀ μ, ∀ β ∈ (S.Dβ μ).support, ∀ γ i k, |coeff (β γ i) k| ≤ βMax
  hw : 2 * (wMax + (∑ k, |coeff S.P.t k|) * S.P.compErr S.P.dv) < S.P.q
  hβ : 2 * βMax < S.P.q

end Suite
end Sylvanite
