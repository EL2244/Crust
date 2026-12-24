import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteStrm
import Sylvanite.Spec.Lemmas.Math.Sample.Small
import Sylvanite.Spec.Lemmas.Eqns.Spec.Concrete
/-! Independent copies under renaming and currying, and `cbdElt`, a ring element with independent CBD(2) coefficients. -/
open scoped ENNReal
namespace Sylvanite
open PMF Privacy Spec.Sample Sample

/-- Independent copies, renumbered. -/
theorem piPMF_comp_equiv {ι κ α : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (p : PMF α) :
    (piPMF fun _ : κ => p).map (· ∘ e) = piPMF fun _ : ι => p := by
  ext y
  have := Privacy.map_equiv_apply (piPMF fun _ : κ => p) (e.arrowCongr (Equiv.refl α)).symm y
  refine Eq.trans this ?_
  simp only [piPMF_apply, ← e.prod_comp]
  simp

theorem piPMF_curry {ι κ α : Type} [Fintype ι] [Fintype κ] (p : PMF α) :
    (piPMF fun _ : ι × κ => p).map Function.curry = piPMF fun _ : ι => piPMF fun _ : κ => p := by
  rw [piPMF_prod, PMF.map_comp]; exact PMF.map_id _

namespace Consts
variable {P : Params}
/-- A ring element with independent CBD(2) coefficients. -/
noncomputable def cbdElt (P : Params) : PMF P.Rz := (piPMF fun _ => cbd2Law).map Neg.ofCoeff

end Consts
end Sylvanite
