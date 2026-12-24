import Common.Laws
import Graupel.Proof.GateMain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Graupel.Proof Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Lem.Abstract
open MeasureTheory ProbabilityTheory Matrix Finset
open Graupel.Rejection.Abstract (Flat flip)
open Graupel.Rejection.Abstract (Layout Move)
open Graupel.Rejection.Abstract (Legal used respond)
open Mldsa.LawG.VU (tA tB LU)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (s0 sig eps)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ Ξ' : Type} [Fintype Ξ] [Fintype Ξ'] {Y : Layout ι J}

def along (e : Ξ ≃ Ξ') (A : Tests Y V Λ Ξ) : Tests Y V Λ Ξ' :=
  ⟨A.v, A.supp, A.P0, A.g, fun j a l ξ => A.pa j a l (e.symm ξ), fun j a l ξ => A.pr j a l (e.symm ξ)⟩
variable (e : Ξ ≃ Ξ') {S : Source Ξ ι} {S' : Source Ξ' ι}

omit [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem gate_along (hx : ∀ ξ, S'.x ξ = S.x (e.symm ξ)) {ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ} {A : Tests Y V Λ Ξ} {zt}
    (h : FairWithin S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt) :
    FairWithin S' ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res (along e A) zt where
  v_le := h.v_le
  P0_pos := h.P0_pos
  P0_sum := h.P0_sum
  g_pos := h.g_pos
  g_le := h.g_le
  c_le := h.c_le
  pa_nonneg j a l ξ := h.pa_nonneg j a l _
  pr_nonneg j a l ξ := h.pr_nonneg j a l _
  total j a ξ := h.total j a _
  window j a l ξ := by rw [hx]; exact h.window j a l _
  above_le j a l ξ := by rw [hx]; exact h.above_le j a l _
  above_ge j a l ξ := by rw [hx]; exact h.above_ge j a l _
  zt_meas := h.zt_meas
  zt_dep := h.zt_dep
  zt_le := h.zt_le
  zt_sum := h.zt_sum
  zt_res := h.zt_res
  label j a l ξ := by rw [hx]; exact h.label j a l _

omit [DecidableEq J] in
theorem proc_along [Countable V] (hx : ∀ ξ, S'.x ξ = S.x (e.symm ξ)) (hw : ∀ ξ, S'.w ξ = S.w (e.symm ξ)) (ρ : ℝ)
    (A : Tests Y V Λ Ξ) {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀)
    (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) :
    process S' ρ (along e A) μ ch hch T = process S ρ A μ ch hch T := by
  unfold process
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e.symm) _ _ fun ξ => ?_
  have r : respond S' ρ (along e A) ξ = respond S ρ A (Equiv.piCongrRight (fun _ => e.symm) ξ) := by
    funext m
    rcases m with _ | m
    · rfl
    · simp only [respond, attempt, hx]; rfl
  simp only [r, hw]; rfl

def shift : ZP ≃ Fin 769 := Equiv.addRight (384 : Fin 769)
theorem tA_shift : ∀ φ : ZP, tA (shift φ) = step0 φ := by decide +kernel
theorem tB_shift : ∀ φ : ZP, tB (shift φ) = step1 φ := by decide +kernel
def renumber (ι : Type) : Hidden ι ≃ Gate.Hidden ι :=
  (Equiv.refl _).prodCongr (Equiv.piCongrRight fun _ => (shift.prodCongr shift).prodCongr (shift.prodCongr shift))

theorem val_shift (φ : (ZP × ZP) × (ZP × ZP)) :
    LU.val ((shift.prodCongr shift).prodCongr (shift.prodCongr shift) φ) = unmixed φ := by
  have : Mldsa.LawG.VU.σ = √(12531020 / 769) := by simp only [Mldsa.LawG.VU.σ, Mldsa.LawG.VU.V, Nat.cast_ofNat]
  rw [unmixed, ← this, ← tA_shift φ.1.1, ← tB_shift φ.1.2, ← tA_shift φ.2.1, ← tB_shift φ.2.2]; rfl
theorem x_renumber (U : Matrix ι ι ℝ) (σ : Signs ι) (ξ) :
    (Gate.source U σ).x ξ = (source U σ).x ((renumber ι).symm ξ) := by
  obtain ⟨ξ, rfl⟩ := (renumber ι).surjective ξ
  rw [Equiv.symm_apply_apply]
  show rho • Rejection.Abstract.flip ξ.1 (U *ᵥ fun i => LU.val _) = rho • Rejection.Abstract.flip ξ.1 (U *ᵥ fun i => unmixed (ξ.2 i))
  simp only [← val_shift]; rfl
theorem w_renumber (U : Matrix ι ι ℝ) (σ : Signs ι) (ξ) :
    (Gate.source U σ).w ξ = (source U σ).w ((renumber ι).symm ξ) := by
  show σ.φ ξ.1 * ((∏ _i : ι, (1 / 769 ^ 4 : ℝ)) / 2 ^ Fintype.card ι) = σ.φ ξ.1 / Fintype.card (Hidden ι)
  simp only [prod_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ZMod.card]
  push_cast
  rw [show ((769 : ℝ) * 769 * (769 * 769)) = 769 ^ 4 by norm_num, one_div, inv_pow]
  field_simp

theorem s0_eq : ((s0 : ℚ) : ℝ) = Rejection.blockFactor := by
  norm_num [s0, Rejection.blockFactor]
theorem sig_eq : ((sig : ℚ) : ℝ) = Rejection.attemptFactor := by
  norm_num [sig, Rejection.attemptFactor]
theorem eps_eq : ((eps : ℚ) : ℝ) = Rejection.blockTerm := by
  norm_num [eps, Rejection.blockTerm]

theorem claim : Claim := by
  intro ι J V Λ _ _ _ _ _ _ Y U σ A hι hJ hU hσ ⟨b, Smax, zt, b0, b1, hS, hG⟩ β _ _ A₀ _ μ _ ch hch legal T M few E hE
  have gated : Gate.Gated (Gate.source U σ) (along (renumber ι) A) :=
    ⟨b, Smax, zt, b0, by norm_num at b1 ⊢; exact b1, by norm_num at hS ⊢; exact hS, by
      have := gate_along (renumber ι) (x_renumber U σ) hG
      rwa [show (16.8 : ℝ) = 84 / 5 by norm_num, show (0.5675 : ℝ) = 5675 / 10000 by norm_num,
        show (0.9602 : ℝ) = 9602 / 10000 by norm_num] at this⟩
  have main := Gate.theoremG ι J V Λ Y U σ _ hι hJ hU hσ gated β A₀ μ ch hch legal T M few E hE
  rw [show (along (renumber ι) A).simulated = along (renumber ι) A.simulated from rfl,
    proc_along _ (x_renumber U σ) (w_renumber U σ), proc_along _ (x_renumber U σ) (w_renumber U σ)] at main
  have p0 : (0 : ℝ) ≤ Rejection.blockFactor := by norm_num [Rejection.blockFactor]
  have p1 : (0 : ℝ) ≤ Rejection.attemptFactor := by norm_num [Rejection.attemptFactor]
  rw [s0_eq, sig_eq, eps_eq, show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 449 / 450 by norm_num, Nat.cast_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at main
  exact main
end Graupel.Lem.Abstract
