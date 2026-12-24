import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Renyi.Resp

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Renyi.Resp (e1)

theorem split_e1_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 3) : e1 ε ≤ 1 + 3 * ε := by
  unfold e1; rw [div_le_iff₀ (by linarith)]; nlinarith

theorem split_rate {Zu Zq Zr e ε δ : ℝ} (hZr : 0 < Zr) (hε0 : 0 ≤ ε) (he1 : 1 ≤ e) (he : e ≤ 1 + 3 * ε)
    (hinv : 1 - 1 / e ≤ 2 * ε) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hlo : (1 - δ) * Zq ≤ Zu) (hhi : Zu ≤ Zq)
    (hqr : Zq ≤ e * Zr) (hrq : Zr ≤ e * Zq) :
    (1 - δ) / e ≤ Zu / Zr ∧ Zu / Zr ≤ e ∧ |Zu / Zr - 1| ≤ 3 * ε + e * δ := by
  have he0 : 0 < e := by linarith
  have hup : Zu / Zr ≤ e := (div_le_iff₀ hZr).mpr (by linarith)
  have hdown : (1 - δ) / e ≤ Zu / Zr := by
    rw [div_le_div_iff₀ he0 hZr]
    nlinarith [mul_le_mul_of_nonneg_left hrq (show 0 ≤ 1 - δ by linarith)]
  have h1e : 1 - 2 * ε ≤ 1 / e := by linarith
  have h2 : (1 - δ) * (1 - 2 * ε) ≤ (1 - δ) / e := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1e (by linarith)
  refine ⟨hdown, hup, ?_⟩
  rw [abs_le]; constructor <;> nlinarith

end Rime.Lemmas.GaussianHints
