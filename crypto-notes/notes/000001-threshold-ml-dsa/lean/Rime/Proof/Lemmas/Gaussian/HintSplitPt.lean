import Rime.Proof.Lemmas.Gaussian.HintDefs2
import Rime.Proof.Lemmas.Hybrids.GQA1
import Rime.Proof.Lemmas.Hybrids.GResp
open Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.Hybrids (DG wP cond SR nsq rho Nd NdV coin)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus gPlus kappa dF psiF Psi)

theorem splitPt {ι : Type} [Fintype ι] (σ v : ι → ℝ) (M α d0 : ℝ) (ac : (ι → ℤ) → ℝ) (hσ : ∀ i, 0 < σ i)
    (hM : 1 < M) (hα : 2 ≤ α) (hd0 : 0 ≤ d0)
    (hac : ∀ x, 0 ≤ ac x ∧ min 1 (aT σ v M x) - d0 ≤ ac x ∧ ac x ≤ min 1 (aT σ v M x) ∧
      (1 ≤ aT σ v M x → ac x = 1)) (x : ι → ℤ) :
    let b := √(nsq σ v)
    let u := ac x * M * rho σ (fun i => (x i : ℝ)) / rho σ (fun i => x i + v i)
    let T := M * rho σ (fun i => (x i : ℝ)) / rho σ (fun i => x i + v i)
    let y := xiS σ v (fun i => x i + v i) - kappa M b
    0 ≤ u ∧ u ≤ 1 ∧ 1 - u ≤ dF b y + d0 * T ∧ Psi α u ≤ psiF α b y + α ^ 2 * d0 ^ 2 / 2 * T ^ 2 := by
  intro b u T y
  obtain ⟨h0, hlo, hhi, h1⟩ := hac x
  have hρ : 0 < rho σ (fun i => (x i : ℝ)) := Real.exp_pos _
  have hρ1 : 0 < rho σ (fun i => (x i : ℝ) + v i) := Real.exp_pos _
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < T := by simp only [T]; positivity
  have hTa : T * aT σ v M x = 1 := by
    simp only [T, aT]; field_simp
  have hu : u = ac x * T := by simp only [u, T]; ring
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hF1 : 0 ≤ dF b y := Renyi.Resp.dF_nonneg hb0 y
  have hF2 : 0 ≤ psiF α b y := Renyi.Resp.psiF_nonneg (by linarith) b y
  by_cases hA : 1 ≤ aT σ v M x
  · have hac1 := h1 hA
    have hσ0 : ∀ j, σ j ≠ 0 := fun j => (hσ j).ne'
    have hv : v ≠ 0 := by
      rintro rfl
      have e : aT σ 0 M x = 1 / M := by
        unfold aT; simp only [Pi.zero_apply, add_zero]; field_simp
      rw [e, le_div_iff₀ hM0, one_mul] at hA
      linarith
    have hvE : eV σ v ≠ 0 := by
      intro h; apply hv; funext j
      have := congrArg (fun z : EuclideanSpace ℝ ι => z j) h
      simp only [eV_apply, PiLp.zero_apply, div_eq_zero_iff] at this
      rcases this with h | h
      · exact h
      · exact absurd h (hσ0 j)
    have hnorm : ‖eV σ v‖ = b := by
      show _ = √(nsq σ v)
      rw [← norm_eV_sq, Real.sqrt_sq (norm_nonneg _)]
    have hbpos : 0 < b := hnorm ▸ norm_pos_iff.mpr hvE
    have hxi : ∀ z, Renyi.Resp.xi (eV σ v) (eV σ z) = xiS σ v z := by
      intro z; unfold Renyi.Resp.xi xiS; rw [inner_eV hσ0, hnorm]
    have hr := Renyi.Resp.ratio_eq hvE hM0 (eV σ fun i => (x i : ℝ))
    rw [eV_add, rho_eV, rho_eV, hnorm, hxi] at hr
    have hTe : T = Real.exp (-(b * y)) := hr
    have hT1 : T ≤ 1 := by nlinarith
    have hy0 : 0 ≤ y := by
      have : -(b * y) ≤ 0 := by
        rw [hTe] at hT1; exact Real.exp_le_one_iff.mp hT1
      by_contra hn
      nlinarith [mul_pos hbpos (neg_pos.mpr (not_le.mp hn))]
    have hud : u = 1 - dF b y := by
      rw [hu, hac1, one_mul, hTe]
      unfold dF
      split_ifs with hy
      · ring
      · have : y = 0 := le_antisymm (not_lt.mp hy) hy0
        rw [this]; simp
    have hPsi : Psi α u = psiF α b y := by rw [hud]; exact Renyi.Resp.Psi_one_sub_dF α b y
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hud]; linarith [Renyi.Resp.dF_lt_one b y]
    · rw [hud]; linarith
    · rw [hud]; nlinarith [mul_nonneg hd0 hT0.le]
    · rw [hPsi]; nlinarith [sq_nonneg (α * d0 * T)]
  · have hA' : aT σ v M x < 1 := not_le.mp hA
    have hmin : min 1 (aT σ v M x) = aT σ v M x := min_eq_right hA'.le
    rw [hmin] at hlo hhi
    have haT0 : 0 < aT σ v M x := by
      unfold aT; positivity
    have hu1 : u ≤ 1 := by
      rw [hu]; nlinarith
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have h1u : 1 - u ≤ d0 * T := by
      rw [hu]
      have : ac x * T ≥ (aT σ v M x - d0) * T := mul_le_mul_of_nonneg_right hlo hT0.le
      nlinarith
    have h1u0 : 0 ≤ 1 - u := by linarith
    refine ⟨hu0, hu1, by linarith, ?_⟩
    have hP := Renyi.Resp.Psi_le_sqD hα hu0 hu1
    have hsq : (1 - u) ^ 2 ≤ (d0 * T) ^ 2 := pow_le_pow_left₀ h1u0 h1u 2
    have : α ^ 2 * (1 - u) ^ 2 / 2 ≤ α ^ 2 * d0 ^ 2 / 2 * T ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg α)
      nlinarith
    linarith

end Rime.Lemmas.GaussianHints
