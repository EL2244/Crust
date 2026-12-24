import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hybrids.TNMaj
open Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87.Num
open Real
open Rime.Lemmas.LiftOpen (Qf)
open Rime.Lemmas.RenyiNumbers (phi phi_pos phi_shift millsLo millsHi millsLo_le le_millsHi)
open Rime.Lemmas.Hybrids.TN (kgT bgT kappa_exp ps_eq)

theorem gPlus_le {g a L b : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (hb : 0 < b) (hk : 0 < kgT g L b) :
    let k := kgT g L b; let s := a * bgT g b
    exp L * Renyi.Resp.gPlus g a b (Renyi.Resp.kappa (exp L) b) (exp L) ≤
      phi k * (millsHi (k + s)⁻¹ - millsLo k⁻¹ + s * (k⁻¹ ^ 2 - 3 * k⁻¹ ^ 4 + 15 * k⁻¹ ^ 6)) := by
  have hsg : 0 < √g := sqrt_pos.2 hg
  have hs : 0 ≤ a * bgT g b := mul_nonneg ha (div_nonneg hb.le hsg.le)
  unfold Renyi.Resp.gPlus
  rw [kappa_exp hb]
  have hexp : a * b * (L / b - b / 2) + a ^ 2 * (b / √g) ^ 2 / 2 = (a * bgT g b) * kgT g L b + (a * bgT g b) ^ 2 / 2 := by
    unfold kgT bgT; field_simp
  have hk' : (L / b - b / 2) * √g = kgT g L b := rfl
  have hs' : a * (b / √g) = a * bgT g b := rfl
  rw [hexp, hk', hs', ps_eq, mul_div_cancel₀ _ (exp_pos L).ne']
  generalize kgT g L b = k at hk ⊢
  generalize a * bgT g b = s at hs ⊢
  have h1 : exp (s * k + s ^ 2 / 2) * Qf (k + s) ≤ phi k * millsHi (k + s)⁻¹ := by
    have := mul_le_mul_of_nonneg_left (le_millsHi (k := k + s) (by linarith)) (exp_pos (s * k + s ^ 2 / 2)).le
    rwa [← mul_assoc, phi_shift] at this
  have h2 := millsLo_le hk
  have h3 := mul_le_mul_of_nonneg_left (RenyiNumbers.ps_le hk) hs
  dsimp only
  nlinarith

def bracket (k₀ k₁ s₀ s₁ : ℚ) : ℚ :=
  let v₁ := 1 / (k₀ + s₀); let v₀ := 1 / (k₁ + s₁); let u₁ := 1 / k₀; let u₀ := 1 / k₁
  v₁ - v₀ ^ 3 + 3 * v₁ ^ 5 - 15 * v₀ ^ 7 + 105 * v₁ ^ 9 - (u₀ - u₁ ^ 3 + 3 * u₀ ^ 5 - 15 * u₁ ^ 7) +
    s₁ * (u₁ ^ 2 - 3 * u₀ ^ 4 + 15 * u₁ ^ 6)
theorem le_bracket {k₀ k₁ s₀ s₁ : ℚ} {k s : ℝ} (h0 : 0 < k₀) (a₀ : (k₀ : ℝ) ≤ k) (a₁ : k ≤ k₁) (z : 0 ≤ s₀) (b₀ : (s₀ : ℝ) ≤ s)
    (b₁ : s ≤ s₁) : millsHi (k + s)⁻¹ - millsLo k⁻¹ + s * (k⁻¹ ^ 2 - 3 * k⁻¹ ^ 4 + 15 * k⁻¹ ^ 6) ≤ bracket k₀ k₁ s₀ s₁ := by
  have h0' : (0 : ℝ) < k₀ := by exact_mod_cast h0
  have z' : (0 : ℝ) ≤ s₀ := by exact_mod_cast z
  have hk : 0 < k := by linarith
  have hs : 0 ≤ s := by linarith
  have v1 : (k + s)⁻¹ ≤ ((k₀ : ℝ) + s₀)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have v0 : ((k₁ : ℝ) + s₁)⁻¹ ≤ (k + s)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have u1 : k⁻¹ ≤ (k₀ : ℝ)⁻¹ := inv_anti₀ h0' a₀
  have u0 : (k₁ : ℝ)⁻¹ ≤ k⁻¹ := inv_anti₀ hk a₁
  have pv : (0 : ℝ) ≤ ((k₁ : ℝ) + s₁)⁻¹ := inv_nonneg.2 (by linarith)
  have pu : (0 : ℝ) ≤ (k₁ : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  unfold bracket millsHi millsLo
  push_cast
  simp only [one_div]
  generalize (k + s)⁻¹ = v at *
  generalize k⁻¹ = u at *
  generalize ((k₀ : ℝ) + s₀)⁻¹ = v₁ at *
  generalize ((k₁ : ℝ) + s₁)⁻¹ = v₀ at *
  generalize (k₀ : ℝ)⁻¹ = u₁ at *
  generalize (k₁ : ℝ)⁻¹ = u₀ at *
  have up := fun n => pow_le_pow_left₀ (pu.trans u0) u1 n
  have un := fun n => pow_le_pow_left₀ pu u0 n
  have vp := fun n => pow_le_pow_left₀ (pv.trans v0) v1 n
  have vn := fun n => pow_le_pow_left₀ pv v0 n
  have B : u ^ 2 - 3 * u ^ 4 + 15 * u ^ 6 ≤ u₁ ^ 2 - 3 * u₀ ^ 4 + 15 * u₁ ^ 6 := by linarith [up 2, un 4, up 6]
  have B0 : 0 ≤ u ^ 2 - 3 * u ^ 4 + 15 * u ^ 6 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 3), sq_nonneg (u - 2 * u ^ 3)]
  have m := mul_le_mul b₁ B B0 (hs.trans b₁)
  linarith [vn 3, vp 5, vn 7, vp 9, up 3, un 5, up 7]
end Rime.Mldsa87.Num
