import Rime.Proof.Lemmas.Renyi.Bridge
open Rime.Lemmas.RenyiNumbers

open Real MeasureTheory

namespace Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.LiftOpen (Qf)
open Rime.Lemmas.RenyiNumbers (phi phi_pos phi_shift Qf_le_one millsLo millsLo_le ratF phi_le_exp)

noncomputable def kgT (g L b : ℝ) : ℝ := (L / b - b / 2) * √g
noncomputable def bgT (g b : ℝ) : ℝ := b / √g

lemma kappa_exp {L b : ℝ} (hb : 0 < b) : Renyi.Resp.kappa (Real.exp L) b = L / b - b / 2 := by
  unfold Renyi.Resp.kappa; rw [Real.log_exp]; field_simp

lemma kgT_sq {g L b : ℝ} (hg : 0 ≤ g) (hb : 0 < b) :
    kgT g L b ^ 2 = g * (L ^ 2 / b ^ 2 - L + b ^ 2 / 4) := by
  unfold kgT
  rw [mul_pow, Real.sq_sqrt hg]
  field_simp
  ring

lemma ps_eq (t : ℝ) : Renyi.Resp.ps t = ps t := Renyi.ps_bridge t

theorem gPlus_le {g a L b : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (hb : 0 < b) (hk : 0 < kgT g L b) :
    Renyi.Resp.gPlus g a b (Renyi.Resp.kappa (Real.exp L) b) (Real.exp L)
      ≤ phi (kgT g L b) / Real.exp L * ratF (kgT g L b) (a * bgT g b) := by
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hs : 0 ≤ a * bgT g b := mul_nonneg ha (div_nonneg hb.le hsg.le)
  unfold Renyi.Resp.gPlus
  rw [kappa_exp hb]
  have hexp : a * b * (L / b - b / 2) + a ^ 2 * (b / √g) ^ 2 / 2
      = (a * bgT g b) * kgT g L b + (a * bgT g b) ^ 2 / 2 := by
    unfold kgT bgT; field_simp
  have hk' : (L / b - b / 2) * √g = kgT g L b := rfl
  have hs' : a * (b / √g) = a * bgT g b := rfl
  rw [hexp, hk', hs', ps_eq]
  generalize kgT g L b = k at hk ⊢
  generalize a * bgT g b = s at hs ⊢
  have h1 : Real.exp (s * k + s ^ 2 / 2) * Qf (k + s) ≤ phi k * (k + s)⁻¹ := by
    have := mul_le_mul_of_nonneg_left (Qf_le_one (k := k + s) (by linarith))
      (Real.exp_pos (s * k + s ^ 2 / 2)).le
    rwa [← mul_assoc, phi_shift] at this
  have h2 := millsLo_le hk
  have h3 := mul_le_mul_of_nonneg_left (ps_le hk) hs
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.exp_pos L).le
  unfold ratF
  unfold millsLo at h2
  nlinarith

theorem etaPlus_le {g L b : ℝ} (hg : 0 < g) (hb : 0 < b) (hk : 3 ≤ kgT g L b) :
    Renyi.Resp.etaPlus g b (Renyi.Resp.kappa (Real.exp L) b) (Real.exp L)
      ≤ bgT g b * (phi (kgT g L b) * (kgT g L b)⁻¹ ^ 2) / Real.exp L := by
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  unfold Renyi.Resp.etaPlus
  rw [kappa_exp hb, ps_eq]
  have hk' : (L / b - b / 2) * √g = kgT g L b := rfl
  rw [hk']
  refine div_le_div_of_nonneg_right ?_ (Real.exp_pos L).le
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hb.le hsg.le)
  refine (ps_le (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (phi_pos _).le)
  have hu : (kgT g L b)⁻¹ ≤ 1 / 3 := (inv_anti₀ (by norm_num) hk).trans (by norm_num)
  have hu0 : 0 < (kgT g L b)⁻¹ := inv_pos.mpr (by linarith)
  generalize (kgT g L b)⁻¹ = u at hu hu0
  have a2 : u ^ 2 ≤ 1 / 9 := by nlinarith
  have a4 : 0 ≤ u ^ 4 := by positivity
  have : 15 * u ^ 6 ≤ 3 * u ^ 4 := by nlinarith
  linarith

end Rime.Lemmas.Hybrids.TN
