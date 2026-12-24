import Freshet.Witness.RowsRaw
import Freshet.Proof.RowsImage
import Freshet.Proof.RowsBudget
/-! # The image of an exact nonce is nearly uniform at the rows -/
noncomputable section
namespace Freshet.Rows
open Common ShortLived ShortLived.Draw ShortLived.Rows
open scoped ENNReal

theorem rows_rawNear : ∀ w ∈ rows, Core.Late.RawNear w.widths ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240) - 1) (1 / 2 ^ 200) := by
  intro w hw
  obtain ⟨h1, h2⟩ := rows_wide w hw
  have s1 : (7970 : ℝ) ≤ spread w.y1 := spread_ge_of (by norm_num) (by norm_num) h1
  have s2 : (1240 : ℝ) ≤ spread w.y2 := spread_ge_of (by norm_num) (by norm_num) h2
  unfold Core.Late.RawNear
  have hd : (1 : ℝ≥0∞) / 2 ^ 200 = ENNReal.ofReal (1 / 2 ^ 200) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  refine le_trans (mean_mono _ fun A _ => ?_) (Smoothing.mostly_7970_1240.trans (le_of_eq hd))
  by_cases hA : Smoothing.Even (1 / 2 ^ 240) 7970 1240 A
  · have hs := Smoothing.implies (1 / 2 ^ 240) 7970 1240 A (by norm_num) (by norm_num) (by norm_num) hA
    have hsm := (hs (fun _ => spread w.y1, fun _ => spread w.y2) (0, 0) (fun _ => s1) (fun _ => s2)).1
    have key : RatioLe (.ofReal (1 + ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240) - 1)))
        ((gauss₂ w.widths.y1 w.widths.y2).map (image A)) (unif (Vec 6 Fq)) := by
      rw [add_sub_cancel]; exact hsm
    rw [if_pos key]; exact zero_le
  · simp only [ind, if_neg hA]
    split_ifs <;> simp

theorem rowsRawNear_core : RowsRawNear := ⟨rows_rawNear, by unfold rawE; norm_num, by unfold rawE; norm_num⟩

theorem rows_small : ∀ w ∈ rows, w.L ≤ 1024 := by decide

set_option exponentiation.threshold 512 in
/-- The terms of the core's second bound, for any signer within the sizes of the rows. -/
theorem late_terms {S : Signer} {W : Widths} (hc : S.cap ≤ 1024) (hk : keyFactor S W (1 / 2 ^ 77) ≤ 1.004)
    (he : endFactor S W (1 / 2 ^ 77) ≤ 1.004) (hb : Core.overBudget S ≤ 1 / 2 ^ 160) (𝒜 : Core.Adversary S) {q : ℕ}
    (hq : q ≤ 2 ^ 129) {eM eS : ℝ} (hM : 0 ≤ eM) (hkey : World.rom.mlwe65 (Core.Late.toKey W 𝒜) ≤ eM)
    (hsis : ∀ g, World.rom.stmsis65 (Core.Late.toSis W g 𝒜) ≤ eS) :
    Core.Late.fresh S q + Core.overBudget S + S.cap ^ 2 / 2 ^ 384 +
      keyFactor S W (1 / 2 ^ 77) * World.rom.mlwe65 (Core.Late.toKey W 𝒜) +
      endFactor S W (1 / 2 ^ 77) * (World.rom.stmsis65 (Core.Late.toSis W none 𝒜) + 1 / 2 ^ 200 +
        (1 + rawE) * (∑ n ∈ Finset.range S.cap, World.rom.stmsis65 (Core.Late.toSis W (some n) 𝒜) + Core.Late.fresh S q)) ≤
      1.004 * eM + 1.005 * (S.cap + 1) * eS + 1.001 / 2 ^ 160 := by
  obtain ⟨-, e0, e1⟩ := rowsRawNear_core
  have hL : (S.cap : ℝ) ≤ 1024 := by exact_mod_cast hc
  have hL0 : (0 : ℝ) ≤ S.cap := Nat.cast_nonneg _
  have hq' : (q : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  have hS : 0 ≤ eS := le_trans ENNReal.toReal_nonneg (hsis none)
  have k0 : 0 ≤ keyFactor S W (1 / 2 ^ 77) := by unfold keyFactor; positivity
  have f0 : 0 ≤ Core.Late.fresh S q := by unfold Core.Late.fresh; positivity
  have f1 : Core.Late.fresh S q ≤ 1 / 2 ^ 240 := by
    unfold Core.Late.fresh
    calc (S.cap : ℝ) * (q + 5 * S.cap + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512)
        ≤ 1024 * (2 ^ 129 + 5 * 1024 + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512) := by gcongr
      _ ≤ _ := by norm_num
  have c1 : (S.cap : ℝ) ^ 2 / 2 ^ 384 ≤ 1 / 2 ^ 240 :=
    calc (S.cap : ℝ) ^ 2 / 2 ^ 384 ≤ 1024 ^ 2 / 2 ^ 384 := by gcongr
      _ ≤ _ := by norm_num
  have m1 : keyFactor S W (1 / 2 ^ 77) * World.rom.mlwe65 (Core.Late.toKey W 𝒜) ≤ 1.004 * eM :=
    (mul_le_mul_of_nonneg_left hkey k0).trans (mul_le_mul_of_nonneg_right hk hM)
  have s1 : ∑ n ∈ Finset.range S.cap, World.rom.stmsis65 (Core.Late.toSis W (some n) 𝒜) ≤ S.cap * eS := by
    refine (Finset.sum_le_card_nsmul _ _ eS fun n _ => hsis (some n)).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
  have r1 : 1 + rawE ≤ 1.0001 := by linarith [show (1 : ℝ) / 2 ^ 238 ≤ 0.0001 by norm_num]
  have s2 : endFactor S W (1 / 2 ^ 77) * (World.rom.stmsis65 (Core.Late.toSis W none 𝒜) + 1 / 2 ^ 200 +
      (1 + rawE) * (∑ n ∈ Finset.range S.cap, World.rom.stmsis65 (Core.Late.toSis W (some n) 𝒜) +
        Core.Late.fresh S q)) ≤ 1.004 * (eS + 1 / 2 ^ 200 + 1.0001 * (S.cap * eS + 1 / 2 ^ 240)) := by
    have p : ∀ g, 0 ≤ World.rom.stmsis65 (Core.Late.toSis W g 𝒜) := fun g => ENNReal.toReal_nonneg
    have p' := Finset.sum_nonneg fun n (_ : n ∈ Finset.range S.cap) => p (some n)
    refine mul_le_mul he (add_le_add (add_le_add (hsis none) le_rfl) (mul_le_mul r1 (add_le_add s1 f1)
      (add_nonneg p' f0) (by norm_num))) ?_ (by norm_num)
    exact add_nonneg (add_nonneg (p none) (by positivity)) (mul_nonneg (by linarith) (add_nonneg p' f0))
  have n1 : (1 : ℝ) / 2 ^ 240 + 1 / 2 ^ 160 + 1 / 2 ^ 240 + 1.004 * (1 / 2 ^ 200 + 1.0001 * (1 / 2 ^ 240)) ≤ 1.001 / 2 ^ 160 := by
    norm_num
  have n2 : 0 ≤ (S.cap : ℝ) * eS := mul_nonneg hL0 hS
  nlinarith

theorem rowsLate_of (h : Core.Late.Bound) : RowsLate := by
  intro w hw 𝒜 q eM eS hq calls hM hkey hsis
  obtain ⟨fit, -, -, hk, he⟩ := rowsFit_core w hw
  obtain ⟨near, e0, -⟩ := rowsRawNear_core
  exact (h w.signer w.widths _ _ rawE (1 / 2 ^ 200) fit e0 (near w hw) (by positivity) 𝒜 q calls).trans
    (late_terms (rows_small w hw) hk he (rowsBudget_core w hw) 𝒜 hq hM hkey hsis)
end Freshet.Rows
