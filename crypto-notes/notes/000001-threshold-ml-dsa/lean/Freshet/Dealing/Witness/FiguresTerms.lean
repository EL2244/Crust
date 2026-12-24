import Freshet.Dealing.Statement.Joined
import Freshet.Witness.Design
/-! # The terms of the joined bound, each in figures

The core's bound for one key, the loss of the locks and the loss of the dealing, for any setting within the sizes of the
specification. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness.Figures
open Common ShortLived Finset

theorem q_real : (Common.q : ℝ) = 8380417 := by norm_num [Common.q]

/-! ## One key -/
section Key
variable {S : Signer} {W : Widths}
theorem keyFactor_pos : 0 ≤ keyFactor S W (1 / 2 ^ 77) := by unfold keyFactor; positivity
theorem endFactor_pos : 0 ≤ endFactor S W (1 / 2 ^ 77) := mul_nonneg keyFactor_pos (Real.exp_pos _).le

theorem short_fig (hc : S.cap ≤ 1024) (hk : keyFactor S W (1 / 2 ^ 77) ≤ 1.004) (he : endFactor S W (1 / 2 ^ 77) ≤ 1.004)
    {h : ℕ} (hq : h ≤ 2 ^ 129) (𝔅 : ShortLived.Adversary S) {εM εS : ℝ} (hM0 : 0 ≤ εM) (hS0 : 0 ≤ εS)
    (hM : World.rom.mlwe65 (toKey W 𝔅) ≤ εM) (hS : World.rom.stmsis65 (toSis W 𝔅) ≤ εS) :
    Core.shortBound S W (1 / 2 ^ 77) (16 / 2 ^ 1000) h 𝔅 ≤ 1 / 2 ^ 800 + 1.004 * (εM + εS) := by
  have hq' : (h : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  have hc' : (S.cap : ℝ) ≤ 1024 := by exact_mod_cast hc
  unfold Core.shortBound
  have h1 : (S.cap : ℝ) * (h + 9 * S.cap + 12) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (1024 : ℝ) * (2 ^ 129 + 9 * 1024 + 12) * (16 / 2 ^ 1000) := by gcongr
      _ ≤ _ := by norm_num
  have h2 := (mul_le_mul_of_nonneg_left hM keyFactor_pos).trans (mul_le_mul_of_nonneg_right hk hM0)
  have h3 := (mul_le_mul_of_nonneg_left hS endFactor_pos).trans (mul_le_mul_of_nonneg_right he hS0)
  linarith

theorem small_fig (hc : S.cap ≤ 1024) {h : ℕ} (hq : h ≤ 2 ^ 129) : Core.small S h ≤ 1 / 2 ^ 239 := by
  have hq' : (h : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  have hc' : (S.cap : ℝ) ≤ 1024 := by exact_mod_cast hc
  unfold Core.small
  calc _ ≤ (16 * (1024 : ℝ) * (2 ^ 129 + 9 * 1024 + 16) + (2 ^ 129 + 9 * 1024 + 16) ^ 2 / 2 ^ 128) / 2 ^ 384 := by gcongr
    _ ≤ _ := by norm_num
end Key

variable {G : Setting}
/-- **The core's bound for one key**: `cap + 1` times the lattice terms and the budget, each with a small excess. -/
theorem perKey_fig {W : Widths} (hc : G.views.S.cap ≤ 1024) (hk : keyFactor G.views.S W (1 / 2 ^ 77) ≤ 1.004)
    (he : endFactor G.views.S W (1 / 2 ^ 77) ≤ 1.004) (hb : Core.overBudget G.views.S ≤ 1 / 2 ^ 160) {h : ℕ} (hq : h ≤ 2 ^ 129)
    (o₀ : G.views.S.Off) (𝔅 : Core.Adversary G.views.S) {εM εS : ℝ} (hM0 : 0 ≤ εM) (hS0 : 0 ≤ εS)
    (hs : ∀ guess, World.rom.mlwe65 (toKey W (Core.embedWith o₀ guess 𝔅)) ≤ εM ∧
      World.rom.stmsis65 (toSis W (Core.embedWith o₀ guess 𝔅)) ≤ εS) :
    perKey W (1 / 2 ^ 77) (16 / 2 ^ 1000) Rows.imageE (1 / 2 ^ 200) o₀ h 𝔅 ≤
      (G.views.S.cap + 1) * (1.005 * (εM + εS) + 1.001 / 2 ^ 160) := by
  obtain ⟨e0, e1⟩ := Freshet.Witness.Design.imageE_bounds
  have hsm := small_fig hc hq
  have hε : 0 ≤ εM + εS := add_nonneg hM0 hS0
  have one (guess) := short_fig hc hk he hq (Core.embedWith o₀ guess 𝔅) hM0 hS0 (hs guess).1 (hs guess).2
  generalize εM + εS = ε at *
  have b0 : (0 : ℝ) ≤ 1 / 2 ^ 800 + 1.004 * ε := by positivity
  have k1 : (1 : ℝ) / 2 ^ 800 + 1.004 * ε ≤ 1.005 * ε + 1.001 / 2 ^ 160 - (1 / 2 ^ 160 + 1 / 2 ^ 239) := by
    have : (1 : ℝ) / 2 ^ 800 ≤ 1.001 / 2 ^ 160 - (1 / 2 ^ 160 + 1 / 2 ^ 239) := by norm_num
    linarith
  have k2 : (1 + 1 / 2 ^ 76) * ((1 : ℝ) / 2 ^ 800 + 1.004 * ε) + 1 / 2 ^ 200 ≤
      1.005 * ε + 1.001 / 2 ^ 160 - (1 / 2 ^ 160 + 1 / 2 ^ 239) := by
    have a1 : (1 + 1 / 2 ^ 76) * ((1 : ℝ) / 2 ^ 800) + 1 / 2 ^ 200 ≤ 1.001 / 2 ^ 160 - (1 / 2 ^ 160 + 1 / 2 ^ 239) := by norm_num
    have a2 : (1 + 1 / 2 ^ 76) * (1.004 : ℝ) ≤ 1.005 := by norm_num
    have a3 := mul_le_mul_of_nonneg_right a2 hε
    linarith
  unfold perKey
  calc _ ≤ (1.005 * ε + 1.001 / 2 ^ 160 - (1 / 2 ^ 160 + 1 / 2 ^ 239)) +
        ∑ _n ∈ range G.views.S.cap, (1.005 * ε + 1.001 / 2 ^ 160 - (1 / 2 ^ 160 + 1 / 2 ^ 239)) +
        (G.views.S.cap + 1) * (1 / 2 ^ 160 + 1 / 2 ^ 239) := by
        refine add_le_add (add_le_add ((one none).trans k1) (sum_le_sum fun n _ => le_trans ?_ k2))
          (mul_le_mul_of_nonneg_left (add_le_add hb hsm) (by positivity))
        refine add_le_add ((mul_le_mul_of_nonneg_left (one (some n)) (by linarith)).trans ?_) le_rfl
        exact mul_le_mul_of_nonneg_right (by linarith) b0
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## The locks -/
/-- At a field of `q^9` elements the loss of the locks is at most `2.001 Q/q^9`. -/
theorem lock_fig {St : Views.Setting} (hF : (Fintype.card St.F : ℝ) = Common.q ^ 9) {Q : ℕ} (h : Q ≤ 2 ^ 190) :
    Views.lockLoss St Q ≤ 2.001 * Q / Common.q ^ 9 := by
  have hQ : (Q : ℝ) ≤ 2 ^ 190 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h2 : (Q : ℝ) ^ 2 ≤ Q * 2 ^ 190 := by rw [sq]; gcongr
  unfold Views.lockLoss
  rw [hF, q_real]
  calc _ ≤ 2 * (Q : ℝ) / 8380417 ^ 9 + Q * 2 ^ 190 / (8380417 ^ 9) ^ 2 + Q / 2 ^ 255 + Q * 2 ^ 190 / 2 ^ 512 := by gcongr
    _ = Q * (2 / 8380417 ^ 9 + 2 ^ 190 / (8380417 ^ 9) ^ 2 + 1 / 2 ^ 255 + 2 ^ 190 / 2 ^ 512) := by ring
    _ ≤ Q * (2.001 / 8380417 ^ 9) := mul_le_mul_of_nonneg_left (by norm_num) h0
    _ = _ := by ring
/-- A valid setting has at most `q^9` elements in the lock's field. -/
theorem field_cap (h : G.Valid) : Fintype.card G.F ≤ Common.q ^ 9 := by
  have := Fintype.card_le_of_injective _ h.2.2.2.2.2.2.2.2.1
  simpa [Fq] using this
/-- So the loss of the locks is at least `2 Q/q^9`. -/
theorem le_lock (h : G.Valid) (Q : ℕ) : 2 * (Q : ℝ) / Common.q ^ 9 ≤ Views.lockLoss G.views Q := by
  have hc : (Fintype.card G.views.F : ℝ) ≤ Common.q ^ 9 := by exact_mod_cast field_cap h
  have hp : (0 : ℝ) < Fintype.card G.views.F := by exact_mod_cast Fintype.card_pos
  unfold Views.lockLoss
  calc 2 * (Q : ℝ) / Common.q ^ 9 ≤ 2 * Q / Fintype.card G.views.F + 0 + 0 + 0 := by
        simp only [add_zero]; gcongr
    _ ≤ _ := by gcongr <;> positivity

/-! ## The dealing -/
/-- With at most 128 parties, 16 repeats, `2^40` sessions and `2^15` lots, the dealing loses at most `2^-255` a call. -/
theorem deal_fig (hN : G.N ≤ 128) (hr : G.reps = 16) (hU : G.U ≤ 2 ^ 40) (hΛ : G.Λ + 1 ≤ 2 ^ 15) {Q : ℕ} (h : Q ≤ 2 ^ 129) :
    lossDeal G Q ≤ Q / 2 ^ 255 := by
  have hQ : (Q : ℝ) ≤ 2 ^ 129 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h2 : (Q : ℝ) ^ 2 ≤ Q * 2 ^ 129 := by rw [sq]; gcongr
  have hN' : (G.N : ℝ) ≤ 128 := by exact_mod_cast hN
  have hf : G.N - G.f ≤ 86 := by show G.N - (G.N - 1) / 3 ≤ 86; omega
  have hc : (((G.N - G.f).choose (G.f + 2) : ℕ) : ℝ) ≤ 2 ^ 86 := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hf)
  have hl : ((G.U * G.N * (G.Λ + 1) + 1 : ℕ) : ℝ) ≤ 2 ^ 40 * 128 * 2 ^ 15 + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hU hN) hΛ) 1
  unfold lossDeal
  rw [hr, q_real]
  calc _ ≤ 3 * (Q : ℝ) * 2 ^ 86 * (2 / 8380417) ^ 16 + (13 * (Q * 2 ^ 129) + (128 + 3) * Q) / 2 ^ 512 +
        4 * Q * (2 ^ 40 * 128 * 2 ^ 15 + 1) / 8380417 ^ 17 + Q / 2 ^ 256 := by gcongr
    _ = Q * (3 * 2 ^ 86 * (2 / 8380417) ^ 16 + (13 * 2 ^ 129 + (128 + 3)) / 2 ^ 512 +
        4 * (2 ^ 40 * 128 * 2 ^ 15 + 1) / 8380417 ^ 17 + 1 / 2 ^ 256) := by ring
    _ ≤ Q * (1 / 2 ^ 255) := mul_le_mul_of_nonneg_left (by norm_num) h0
    _ = _ := by ring
end Freshet.Dealing.Witness.Figures
