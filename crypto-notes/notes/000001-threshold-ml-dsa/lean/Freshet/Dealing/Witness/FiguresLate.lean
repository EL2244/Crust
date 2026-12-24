import Freshet.Dealing.Witness.Figures
import Freshet.Proof.RowsRaw
/-! # The second form of the joined bound in figures (proofs of `LateFigures` and `LateAttempts`) -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Finset

namespace Figures
variable {N : ℕ} {C : Finset (Fin N)} {U K : ℕ} {pre : Bytes} {start : ℕ} {first : Fin U → ℕ}
theorem late_fig (hfit : CommitteeFit) (h4 : 4 ≤ N) (hN : N ≤ 128) (hC : #C = (N - 1) / 3) (hK1 : 1 ≤ K) (hK : K ≤ 16)
    (hU : U ≤ 2 ^ 40) (𝒜 : Adversary (committee N C U K pre start first)) {qh qm : ℕ} {εM εS : ℝ} (hh : qh ≤ 2 ^ 128)
    (hm : qm ≤ 2 ^ 64) (hsol : LateSolvers (rowOf (committee N C U K pre start first).f).widths 𝒜 εM εS) :
    boundLate 2002 (rowOf (committee N C U K pre start first).f).widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200) 𝒜 qh qm ≤
      forged 𝒜 + 1.004 * K * U * εM + 1.005 * ((committee N C U K pre start first).L + 1) * K * U * εS +
        1.001 * K * U / 2 ^ 160 + 2.001 * (qh + (2 * N + K + 10) * qm + N * U * K) / Common.q ^ 9 +
        (qh + qm * (committee N C U K pre start first).perMove) / 2 ^ 255 := by
  obtain ⟨hw, -, -, hS, -⟩ := hfit.1 N C U K pre start first h4 hN hC hK1
  have hp := committee_perMove (C := C) (pre := pre) (start := start) (first := first) h4 hN hK
  have hl := committee_lots (C := C) (pre := pre) (start := start) (first := first) h4 hK
  have hF := committee_card (C := C) (K := K) (pre := pre) (start := start) (first := first)
  have hL : (committee N C U K pre start first).L ≤ 1024 := (rowOf_L _).2
  have eN : (committee N C U K pre start first).N = N := rfl
  have eU : (committee N C U K pre start first).U = U := rfl
  have eK : (committee N C U K pre start first).K = K := rfl
  have er : (committee N C U K pre start first).reps = 16 := rfl
  generalize committee N C U K pre start first = G at *
  obtain ⟨-, -, -, hk, he⟩ := Rows.rowsFit_core _ hw
  have hb := Rows.rowsBudget_core _ hw
  rw [← hS] at hk he hb
  have ecap : G.views.S.cap = G.L := rfl
  have hq : G.coreCalls 2002 qh qm ≤ 2 ^ 129 := by unfold Setting.coreCalls; omega
  have hmp : qm * G.perMove ≤ 2 ^ 64 * 2 ^ 36 := Nat.mul_le_mul hm hp
  have hd := deal_fig (G := G) (Q := qh + qm * G.perMove) (by omega) er (by omega) (by omega) (by omega)
  have eg : Views.gCalls G.views (qh + (G.K + 2) * qm) qm = qh + (2 * N + K + 10) * qm + N * U * K := by
    show qh + (G.K + 2) * qm + (2 * G.N + 8) * qm + G.N * (G.U * G.K) = _
    rw [eN, eU, eK]; ring
  have h1 : (2 * N + K + 10) * qm ≤ (2 * 128 + 16 + 10) * 2 ^ 64 := Nat.mul_le_mul (by omega) hm
  have h2 : N * U * K ≤ 128 * 2 ^ 40 * 16 := Nat.mul_le_mul (Nat.mul_le_mul hN hU) hK
  have hlock := lock_fig hF (Q := qh + (2 * N + K + 10) * qm + N * U * K) (by omega)
  unfold boundLate
  rw [eg]
  calc _ ≤ forged 𝒜 + ((qh + qm * G.perMove : ℕ) : ℝ) / 2 ^ 255 +
        ∑ _j ∈ range (G.U * G.K), (1.004 * εM + 1.005 * ((G.views.S.cap : ℝ) + 1) * εS + 1.001 / 2 ^ 160) +
          2.001 * ((qh + (2 * N + K + 10) * qm + N * U * K : ℕ) : ℝ) / Common.q ^ 9 :=
        add_le_add (add_le_add (add_le_add le_rfl hd) (sum_le_sum fun j _ =>
          Rows.late_terms (ecap ▸ hL) hk he hb _ hq hsol.1 (hsol.2.2 j).1 (hsol.2.2 j).2)) hlock
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, ecap]
        rw [eU, eK]; push_cast; ring

theorem keys_four {x : ℕ} (hV : K * (rowOf x).L = 1024) : K ≤ 4 := by
  have : K * 256 ≤ K * (rowOf x).L := Nat.mul_le_mul_left _ (rowOf_L _).1
  omega
theorem late_attempts_fig (hfit : CommitteeFit) {A : ℕ} (h4 : 4 ≤ N) (hN : N ≤ 128) (hC : #C = (N - 1) / 3)
    (hV : K * (rowOf ((N - 1) / 3)).L = 1024) (hA : A ≤ 256) (hU : U ≤ A * 2 ^ 20)
    (𝒜 : Adversary (committee N C U K pre start first)) {qh qm : ℕ} {εM εS : ℝ} (hh : qh ≤ 2 ^ 128) (hm : qm ≤ 2 ^ 64)
    (hsol : LateSolvers (rowOf (committee N C U K pre start first).f).widths 𝒜 εM εS) :
    boundLate 2002 (rowOf (committee N C U K pre start first).f).widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200) 𝒜 qh qm ≤
      forged 𝒜 + 1.004 * A * K * 2 ^ 20 * εM + 1.01 * A * 2 ^ 30 * εS + 1.001 * A * K / 2 ^ 140 +
        1.01 * (qh + (2 * N + K + 10) * qm + N * U * K) / 2 ^ 206 +
        (qh + qm * (committee N C U K pre start first).perMove) / 2 ^ 255 := by
  obtain ⟨hK1, hK⟩ := keys_le hV
  refine (late_fig hfit h4 hN hC hK1 hK (by omega) 𝒜 hh hm hsol).trans ?_
  have hLK : (((committee N C U K pre start first).L : ℝ) + 1) * K ≤ 1028 := by
    have := keys_four hV
    have : ((rowOf ((N - 1) / 3)).L + 1) * K ≤ 1028 := by rw [Nat.add_mul, Nat.mul_comm, hV]; omega
    exact_mod_cast this
  have hU' : (U : ℝ) ≤ A * 2 ^ 20 := by exact_mod_cast hU
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hLU : (((committee N C U K pre start first).L : ℝ) + 1) * K * U ≤ 1028 * (A * 2 ^ 20) := by gcongr
  have hX : (0 : ℝ) ≤ qh + (2 * N + K + 10) * qm + N * U * K := by positivity
  generalize ((qh : ℝ) + (2 * N + K + 10) * qm + N * U * K) = X at *
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_) le_rfl
  · refine mul_le_mul_of_nonneg_right ?_ hsol.1
    calc (1.004 : ℝ) * K * U ≤ 1.004 * K * (A * 2 ^ 20) := by gcongr
      _ = _ := by ring
  · refine mul_le_mul_of_nonneg_right ?_ hsol.2.1
    calc _ = 1.005 * ((((committee N C U K pre start first).L : ℝ) + 1) * K * U) := by ring
      _ ≤ 1.005 * (1028 * (A * 2 ^ 20)) := by gcongr
      _ = A * (1.005 * 1028 * 2 ^ 20) := by ring
      _ ≤ A * (1.01 * 2 ^ 30) := mul_le_mul_of_nonneg_left (by norm_num) hA0
      _ = _ := by ring
  · calc (1.001 : ℝ) * K * U / 2 ^ 160 ≤ 1.001 * K * (A * 2 ^ 20) / 2 ^ 160 := by gcongr
      _ = _ := by ring
  · rw [q_real]
    calc _ = X * (2.001 / 8380417 ^ 9) := by ring
      _ ≤ X * (1.01 / 2 ^ 206) := mul_le_mul_of_nonneg_left (by norm_num) hX
      _ = _ := by ring
end Figures

open Figures
theorem late_figures (hfit : CommitteeFit) (h : UnforgeableLate) : LateFigures := by
  intro N C U K pre start first h4 hN hC hK1 hK hU G 𝒜 qh qm εM εS c1 c2 hh hm hsol
  obtain ⟨-, a1, a2, -, a3, -, near, -⟩ := hfit.1 N C U K pre start first h4 hN hC hK1
  have e0 := Rows.rowsRawNear_core.2.1
  exact (h _ 2002 a1 a2 _ _ _ _ _ a3 e0 near (by positivity) 𝒜 qh qm c1 c2).trans
    (late_fig hfit h4 hN hC hK1 hK hU 𝒜 hh hm hsol)

theorem late_attempts (hfit : CommitteeFit) (h : UnforgeableLate) (h' : Showing.UnforgeableLate) : LateAttempts := by
  intro N C U K A pre start first h4 hN hC hV hA1 hA hU G
  obtain ⟨hK1, hK⟩ := keys_le hV
  obtain ⟨-, a1, a2, -, a3, -, near, -⟩ := hfit.1 N C U K pre start first h4 hN hC hK1
  have e0 := Rows.rowsRawNear_core.2.1
  refine ⟨keys_four hV, fun qh qm εM εS hh hm => ?_⟩
  have tot := attempts_total hN hK hA hU hh hm
    (committee_perMove (C := C) (pre := pre) (start := start) (first := first) h4 hN hK)
  have h0 : (0 : ℝ) ≤ qh / 2 ^ 256 := by positivity
  have hb : 1.001 * (A : ℝ) * K / 2 ^ 140 ≤ 1.01 * A / 2 ^ 130 := by
    have : (K : ℝ) ≤ 4 := by exact_mod_cast keys_four hV
    calc _ ≤ 1.001 * (A : ℝ) * 4 / 2 ^ 140 := by gcongr
      _ = A * (1.001 * 4 / 2 ^ 140) := by ring
      _ ≤ A * (1.01 / 2 ^ 130) := mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨fun 𝒜 c1 c2 hsol => ?_, fun 𝒜 c1 c2 hsol => ?_⟩
  · have main := (h _ 2002 a1 a2 _ _ _ _ _ a3 e0 near (by positivity) 𝒜 qh qm c1 c2).trans
      (late_attempts_fig hfit h4 hN hC hV hA hU 𝒜 hh hm hsol)
    exact ⟨main, main.trans (by linarith)⟩
  · have main := (h' _ 2002 a1 a2 _ _ _ _ _ a3 e0 near (by positivity) 𝒜 qh qm c1 c2).trans
      (add_le_add (late_attempts_fig hfit h4 hN hC hV hA hU (Showing.toBase 𝒜) hh hm hsol) le_rfl)
    exact main.trans (by linarith)
end Freshet.Dealing.Witness
