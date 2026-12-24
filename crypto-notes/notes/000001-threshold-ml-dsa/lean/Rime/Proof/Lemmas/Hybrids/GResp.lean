import Rime.Proof.Lemmas.Hybrids.GBase
import Rime.Proof.Lemmas.Renyi.Resp

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.Hybrids

set_option linter.unusedSectionVars false

section eucl
variable {κ : Type} [Fintype κ]

noncomputable def eV (σ x : κ → ℝ) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j => x j / σ j

theorem eV_apply (σ x : κ → ℝ) (j : κ) : eV σ x j = x j / σ j := rfl

theorem norm_eV_sq (σ x : κ → ℝ) : ‖eV σ x‖ ^ 2 = nsq σ x := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eV_apply, Real.norm_eq_abs, sq_abs]

theorem inner_eV {σ : κ → ℝ} (hσ : ∀ j, σ j ≠ 0) (x v : κ → ℝ) :
    inner ℝ (eV σ x) (eV σ v) = ∑ j, x j * v j / σ j ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eV_apply, RCLike.inner_apply, conj_trivial]
  field_simp [hσ j]

theorem eV_sub (σ x y : κ → ℝ) : eV σ x - eV σ y = eV σ (x - y) := by
  ext j; simp [eV_apply, sub_div]

theorem eV_add (σ x y : κ → ℝ) : eV σ x + eV σ y = eV σ (x + y) := by
  ext j; simp [eV_apply, add_div]

theorem eV_surj {σ : κ → ℝ} (hσ : ∀ j, σ j ≠ 0) (u : EuclideanSpace ℝ κ) :
    u = eV σ fun j => σ j * u j := by
  ext j; simp only [eV_apply]; field_simp [hσ j]

theorem rho_eV (σ x : κ → ℝ) : Renyi.Resp.rho (eV σ x) = rho σ x := by
  unfold Renyi.Resp.rho rho; rw [norm_eV_sq]

theorem NSig_eV (σ x : κ → ℝ) : Renyi.Resp.NSig (Cn σ) (eV σ x) = Nd σ x := by
  unfold Renyi.Resp.NSig; rw [rho_eV, Nd_eq]

theorem NSigV_eV {σ : κ → ℝ} (hσ : ∀ j, σ j ≠ 0) (ω : ℝ) {v : κ → ℝ} (hv : nsq σ v ≠ 0) (x : κ → ℝ) :
    Renyi.Resp.NSigV (Cn σ) ω (‖eV σ v‖⁻¹ • eV σ v) (eV σ x) = NdV σ ω v x := by
  unfold Renyi.Resp.NSigV NdV
  rw [inner_smul_right, inner_eV hσ, norm_eV_sq, mul_pow, inv_pow, norm_eV_sq]
  unfold Cn
  congr 2
  field_simp
end eucl

theorem coin_true (p : ℝ≥0∞) : coin p true = min p 1 := rfl
theorem coin_false (p : ℝ≥0∞) : coin p false = 1 - min p 1 := rfl

end Rime.Lemmas.Hybrids
