import RangeKeys.Statement.Rows
import ShortLived.Proof.AtRows
/-! # The bound at the rows, with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys
open Common ShortLived Finset

theorem Setting.OnRow.signer {G : Setting} {r : Row} (h : G.OnRow r) : G.signer = r.signer G.L := by
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := h
  rw [Setting.signer, Row.signer, h1, h2, h3, h4, h5]
theorem atRows_of (hC : Classically) : AtRows := by
  intro G E w hG r hr hU hΛ 𝒜 k n m hA hk hc
  obtain ⟨fit, -, -, fac⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fit fac
  have h := hC G E w hG _ _ _ fit 𝒜 k n m hA hk
  have l : lattice E 𝒜 r.widths (1 / 2 ^ 77) ≤ 1.004 * stock E 𝒜 r.widths := by
    rw [lattice, stock, mul_sum]
    exact sum_le_sum fun τ _ => Rows.lattice_le (fac hr.2.2.2.2.2.2) _ (Rows.stmsis_nonneg _)
  have m1 : m ≤ G.extra w n m := by unfold Setting.extra; nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * w), Nat.zero_le n]
  have c0 : (2 * k + G.extra w n m : ℝ) ≤ 2 ^ 130 := by exact_mod_cast hc
  have c1 : (m : ℝ) ≤ 2 ^ 130 := by exact_mod_cast m1.trans ((Nat.le_add_left _ _).trans hc)
  have c2 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)
  have c3 : (G.U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c4 : (G.N : ℝ) ≤ 128 := by exact_mod_cast hG.size.2
  have c5 : (G.Λ : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hΛ
  have t1 : (2 * k + G.extra w n m : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 130) ^ 2 / 2 ^ 512 := by gcongr
  have t2 : ((2 * k + G.extra w n m : ℝ) + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 ≤
      (2 ^ 130 + (2 ^ 40 * 128 * 2 ^ 13) ^ 2) / (q : ℝ) ^ 17 := by gcongr
  have t3 : (G.U : ℝ) * G.L * ((2 * k + G.extra w n m : ℝ) + 4 * G.L + 8 * m + 4) * (16 / 2 ^ 1000) ≤
      2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) := by gcongr
  have t4 : ((2 : ℝ) ^ 128) ^ 2 / 2 ^ 512 + (2 ^ 130 + (2 ^ 40 * 128 * 2 ^ 13) ^ 2) / (q : ℝ) ^ 17 +
      2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 250 := by norm_num [q]
  simp only at h
  linarith
end RangeKeys
