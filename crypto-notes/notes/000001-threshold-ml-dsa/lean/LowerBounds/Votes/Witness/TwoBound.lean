import LowerBounds.Votes.Witness.Two
import LowerBounds.Votes.Proof.Cert.Bytes
/-! Witness: at 192 bits the bound is at least 370 bits, and the certificate has 390. -/

namespace LowerBounds.Votes.Cert.Two
open Finset LowerBounds.Votes.Cert LowerBounds.Votes.Cert.One

theorem inst2_cert : Sound (Sc2 195) 192 1 ∧ (369 : ℝ) < (195 + 195 : ℕ) := by
  have hS : Sound (Sc2 195) 192 1 := by simpa using sound2 (t := 195) (by norm_num)
  refine ⟨hS, cert_gt (Sc2 195) 192 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hS 369 ?_⟩
  · simp [Bs]
  · linarith [inst2.1]

theorem inst2_cert_hyps : Sound (Sc2 195) 192 1 ∧ 2 * 2 * 2 ^ 10 ≤ 2 ^ 192 ∧ 0 * 2 ^ 10 ≤ 2 ^ 192 ∧
    2 ^ 192 ≤ Fintype.card (Bs 195) ∧ (370 : ℝ) ≤ certBits 192 1 2 2 ∧ certBits 192 1 2 2 ≤ (195 + 195 : ℕ) := by
  have hS : Sound (Sc2 195) 192 1 := inst2_cert.1
  have hY : 2 ^ 192 ≤ Fintype.card (Bs 195) := by simp [Bs]
  exact ⟨hS, by norm_num, by norm_num, hY, inst2.1,
    cert_bound (Sc2 195) 192 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hY hS⟩

end LowerBounds.Votes.Cert.Two
