import Freshet.Dealing.Witness.Main
import Freshet.Dealing.Proof.Opened
/-! # The bound for opened sessions, in figures

`OpenedFigures` evaluates `Unnumbered.UnforgeableOpened` at each committee, with up to `2^156` names. At 25 parties, `2^30` views and one try for each range of
1,024 views, `m K = 2^20`, so the factors are those of Theorem 1 of `proofs/freshet.md`, and the statistical terms stay under `1.1 · 2^-78` at `2^128` calls. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-- **The bound in figures**, for `2^128` names under each of `2^28` shapes, and requests in at most `m` sessions of at most 16 keys. -/
def OpenedFigures : Prop := ∀ (N : ℕ) (C : Finset (Fin N)) (U K : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → 1 ≤ K → K ≤ 16 → U ≤ 2 ^ 156 →
  let G := committee N C U K pre start first
  ∀ (𝒜 : Showing.Adversary G) (m qh qm : ℕ) (εM εS : ℝ), (∀ i, NamesAtMost Showing.Move.session m (𝒜 i) ∅) →
  (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) → qh + G.D * qm ≤ 2 ^ 128 → qm ≤ 2 ^ 64 →
  let 𝔅 := Showing.toBase (Unnumbered.toNumbered 𝒜)
  0 ≤ εM → (∀ n, World.rom.mlwe65 (Core.Late.toKey (rowOf G.f).widths (Views.toNth n (toViews 𝔅))) ≤ εM ∧
    ∀ guess, World.rom.stmsis65 (Core.Late.toSis (rowOf G.f).widths guess (Views.toNth n (toViews 𝔅))) ≤ εS) →
  Unnumbered.chance 𝒜 Ending.Forged ≤ forged 𝔅 + K * m * (1.004 * εM + 1.005 * (G.L + 1) * εS + 1.001 / 2 ^ 160) + 1.1 / 2 ^ 78

namespace Figures
/-- With up to `2^156` names the dealing loses at most `2^-210` a call. -/
theorem deal_names {G : Setting} (hN : G.N ≤ 128) (hr : G.reps = 16) (hU : G.U ≤ 2 ^ 156) (hΛ : G.Λ + 1 ≤ 2 ^ 15) {Q : ℕ} (h : Q ≤ 2 ^ 129) :
    lossDeal G Q ≤ Q / 2 ^ 210 := by
  have hQ : (Q : ℝ) ≤ 2 ^ 129 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h2 : (Q : ℝ) ^ 2 ≤ Q * 2 ^ 129 := by rw [sq]; gcongr
  have hN' : (G.N : ℝ) ≤ 128 := by exact_mod_cast hN
  have hf : G.N - G.f ≤ 86 := by show G.N - (G.N - 1) / 3 ≤ 86; omega
  have hc : (((G.N - G.f).choose (G.f + 2) : ℕ) : ℝ) ≤ 2 ^ 86 := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hf)
  have hl : ((G.U * G.N * (G.Λ + 1) + 1 : ℕ) : ℝ) ≤ 2 ^ 156 * 128 * 2 ^ 15 + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hU hN) hΛ) 1
  unfold lossDeal
  rw [hr, q_real]
  calc _ ≤ 3 * (Q : ℝ) * 2 ^ 86 * (2 / 8380417) ^ 16 + (13 * (Q * 2 ^ 129) + (128 + 3) * Q) / 2 ^ 512 +
        4 * Q * (2 ^ 156 * 128 * 2 ^ 15 + 1) / 8380417 ^ 17 + Q / 2 ^ 256 := by gcongr
    _ = Q * (3 * 2 ^ 86 * (2 / 8380417) ^ 16 + (13 * 2 ^ 129 + (128 + 3)) / 2 ^ 512 +
        4 * (2 ^ 156 * 128 * 2 ^ 15 + 1) / 8380417 ^ 17 + 1 / 2 ^ 256) := by ring
    _ ≤ Q * (1 / 2 ^ 210) := mul_le_mul_of_nonneg_left (by norm_num) h0
    _ = _ := by ring
end Figures

open Figures in
theorem openedFigures : OpenedFigures := by
  intro N C U K pre start first h4 hN hC hK1 hK hU G 𝒜 m qh qm εM εS hn c1 c2 hh hm 𝔅 hM hsol
  obtain ⟨hw, a1, a2, hS, a3, -, near, -⟩ := committeeFit.1 N C U K pre start first h4 hN hC hK1
  refine (Unnumbered.unforgeableOpened _ 2002 a1 a2 _ _ _ _ _ a3 Rows.rowsRawNear_core.2.1 near (by positivity) 𝒜 m qh qm hn c1 c2).trans ?_
  have hp : G.perMove ≤ 2 ^ 36 := committee_perMove h4 hN hK
  have hl : G.Λ + 1 ≤ 2 ^ 15 := Nat.succ_le_of_lt ((committee_lots h4 hK).trans_lt (by norm_num))
  have hF : (Fintype.card G.views.F : ℝ) = Common.q ^ 9 := committee_card
  have hL : G.views.S.cap ≤ 1024 := (rowOf_L _).2
  obtain ⟨-, -, -, hk, he⟩ := Rows.rowsFit_core _ hw
  have hb := Rows.rowsBudget_core _ hw
  rw [← hS] at hk he hb
  have eN : G.N = N := rfl
  have eK : G.K = K := rfl
  have hD : qm ≤ G.D * qm := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have small : Unnumbered.added G qh qm ≤ 1 / 2 ^ 127 := by
    have x1 : ((qh + G.D * qm : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
    have x2 : ((qh + qm : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : qh + qm ≤ 2 ^ 128)
    calc _ ≤ (2 : ℝ) ^ 128 / 2 ^ 256 + (2 ^ 128) ^ 2 / 2 ^ 512 := by unfold Unnumbered.added; gcongr
      _ ≤ _ := by norm_num
  generalize qh + G.D * qm = Q at *
  have hq : G.coreCalls 2002 Q qm ≤ 2 ^ 129 := by unfold Setting.coreCalls; omega
  have m1 : qm * G.perMove ≤ 2 ^ 64 * 2 ^ 36 := Nat.mul_le_mul hm hp
  have m2 : (2 * G.N + 2 * G.K + 10) * qm ≤ 298 * 2 ^ 64 := Nat.mul_le_mul (by omega) hm
  have hd := deal_names (G := G) (Q := Q + qm * G.perMove) hN rfl hU hl (by omega)
  have hlock := lock_fig hF (Q := Q + (2 * G.N + 2 * G.K + 10) * qm) (by omega)
  have x1 : ((Q + qm * G.perMove : ℕ) : ℝ) ≤ 2 ^ 128 + 2 ^ 100 := by exact_mod_cast (by omega : Q + qm * G.perMove ≤ 2 ^ 128 + 2 ^ 100)
  have x2 : ((Q + (2 * G.N + 2 * G.K + 10) * qm : ℕ) : ℝ) ≤ 2 ^ 128 + 2 ^ 73 := by
    exact_mod_cast (by omega : Q + (2 * G.N + 2 * G.K + 10) * qm ≤ 2 ^ 128 + 2 ^ 73)
  have d : lossDeal G (Q + qm * G.perMove) ≤ (2 ^ 128 + 2 ^ 100) / 2 ^ 210 := hd.trans (by gcongr)
  have l : Views.lockLoss G.views (Q + (2 * G.N + 2 * G.K + 10) * qm) ≤ 2.001 * (2 ^ 128 + 2 ^ 73) / 8380417 ^ 9 :=
    hlock.trans (by rw [q_real]; gcongr)
  have keys := (sum_le_sum (s := range (G.K * m)) fun n _ => Rows.late_terms hL hk he hb _ hq hM (hsol n).1 (hsol n).2).trans_eq
    (show _ = K * m * (1.004 * εM + 1.005 * (G.L + 1) * εS + 1.001 / 2 ^ 160) by
      rw [sum_const, card_range, nsmul_eq_mul, eK, show G.views.S.cap = G.L from rfl]; push_cast; ring)
  have room : ((2 : ℝ) ^ 128 + 2 ^ 100) / 2 ^ 210 + 2.001 * (2 ^ 128 + 2 ^ 73) / 8380417 ^ 9 + 1 / 2 ^ 127 ≤ 1.1 / 2 ^ 78 := by norm_num
  unfold boundOpened perKeyLate
  linarith
end Freshet.Dealing.Witness
