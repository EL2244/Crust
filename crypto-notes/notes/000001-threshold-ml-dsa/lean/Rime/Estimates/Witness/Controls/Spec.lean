import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Rest
/-! # Suite 7: two controls of the check on residuals -/
noncomputable section
namespace Rime.Estimates.Control
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}
/-- ready refuses a failed draw of noise. -/
def VoidRefused : Prop := ∀ (ρ : Row) (W : World ρ.n) i E X (j : Fin ρ.n) v, ρ.noise i j = some v →
  gaussianSample (v.1, 1) (v.2, 1) (X j) = none → Masked.ready (W := W) i E X = false
/-- ready refuses a residual that fails the key check. -/
def RestRefused : Prop := ∀ (ρ : Row) (W : World ρ.n) i E X (S : SignerSet (Masked.setting ρ W)), i ∈ S.1 →
  keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (Masked.rest i E X S) = false → Masked.ready (W := W) i E X = false
end Rime.Estimates.Control
