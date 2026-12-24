import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Common.MLDSA
-- A copy of `Common.Regularity.Proof.Plan`, cut to what is used here, with no constant changed.
/-! # The plan of the proof, with one proposition for each step -/
noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring
open scoped BigOperators

/-! ## Elements vanishing at the roots outside a set -/

/-- The elements of the ring that vanish at each root outside J. -/
def ideal (J : Finset (Fin 256)) : Finset (Fin 256 → Fq) := {x | ∀ i ∉ J, ev (rt i) x = 0}
/-- Any |J| consecutive coefficients determine an element of the ideal. -/
def Determined : Prop := ∀ J (b : ℕ), b + #J ≤ 256 → ∀ x ∈ ideal J,
  (∀ e : Fin 256, b ≤ e → e < b + #J → x e = 0) → x = 0
end Common.Regularity
