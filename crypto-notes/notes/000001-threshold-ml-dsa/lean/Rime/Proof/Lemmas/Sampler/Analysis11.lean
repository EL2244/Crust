import Rime.Proof.Lemmas.Sampler.Analysis10

open scoped BigOperators

set_option exponentiation.threshold 400

namespace Rime.Lemmas.Sampler.Analysis
open Rime.Lemmas.Sampler.Close

variable {num den : ℕ}

theorem J0.PV_even (h : J0 num den) (y : ℤ) : PV (blk num den) (-y) = PV (blk num den) y := by
  rw [h.PV_eq, h.PV_eq, Int.natAbs_neg]; simp [neg_eq_zero]

theorem J0.PV_out (h : J0 num den) {y : ℤ} (hy : y ∉ Wn num den) : PV (blk num den) y = 0 := by
  unfold Wn at hy; rw [Finset.mem_Icc] at hy
  have hy0 : y ≠ 0 := by intro h0; subst h0; omega
  rw [h.PV_eq, if_neg hy0]
  split_ifs with hlt
  · rw [h.nJ_pos_eq (by omega) hlt, fJ_beyond hlt (by omega)]; simp
  · simp

theorem J0.PV_sum (h : J0 num den) : ∑ y ∈ Wn num den, PV (blk num den) y = 1 := by
  unfold Wn
  rw [sum_Icc_even _ h.PV_even]
  have hsplit : ∑ g ∈ Finset.Ico 1 256, fJ num den g = ∑ g ∈ Finset.Icc 1 (Gc num den), fJ num den g := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (Gc num den)) (fun g hg => by
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hg ⊢; have := @Gc_le num den; omega)]
    intro g hg hgn; simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hg hgn
    exact fJ_beyond (by omega) (by omega)
  have h0 : PV (blk num den) 0 = (nJ num den 0 : ℝ) / 2 ^ 104 := by
    rw [h.PV_eq, if_pos rfl]; push_cast
    first
    | (field_simp; ring)
    | field_simp
  have hg : ∀ g ∈ Finset.Icc 1 (Gc num den), PV (blk num den) ((g : ℤ) : ℤ) = (fJ num den g : ℝ) / 2 ^ 105 := by
    intro g hg
    rw [Finset.mem_Icc] at hg
    have hg256 : g < 256 := by have := @Gc_le num den; omega
    rw [h.PV_eq, if_neg (by omega), Int.natAbs_natCast, if_pos hg256, h.nJ_pos_eq hg.1 hg256]
  rw [h0, Finset.sum_congr rfl hg, h.nJ_zero_eq, hsplit, ← Finset.sum_div]
  push_cast
  field_simp
  ring

theorem J0.D_sum (h : J0 num den) :
    ∑ y ∈ Wn num den, DV num den y = Scut num den / ∑' z : ℤ, gau (Vr num den) z := by
  simp_rw [DV_eq]
  rw [← Finset.sum_div]; rfl

theorem J0.main (h : J0 num den) : SampClose num den 16384 (87 / 100 / 2 ^ 96) (1 / 2 ^ 23) := by
  obtain ⟨T, hT0, hTle, hZ⟩ := h.tail_small
  have hV := h.V_pos
  have hSc1 := @Scut_ge_one num den
  have hSc0 : 0 < Scut num den := by linarith
  have hZSc : Scut num den ≤ ∑' z : ℤ, gau (Vr num den) z := by rw [hZ]; linarith
  have hZ0 : 0 < ∑' z : ℤ, gau (Vr num den) z := by linarith
  have hZ512 : ∑' z : ℤ, gau (Vr num den) z ≤ 512 := by
    rw [hZ]
    have := h.Scut_le
    have : T ≤ 511 / 2 ^ 97 := hTle.trans (by gcongr)
    have : (511 : ℝ) / 2 ^ 97 ≤ 1 := by norm_num
    linarith
  have hD : ∀ y, 0 < DV num den y := fun y => by rw [DV_eq]; exact div_pos (gau_pos _ _) hZ0
  have hP0 : ∀ y, 0 ≤ PV (blk num den) y := fun y => PV_nonneg' _ y
  have hτ : 1 - ∑ y ∈ Wn num den, DV num den y ≤ 1 / 2 ^ 97 := by
    rw [h.D_sum, hZ]
    have e : 1 - Scut num den / (Scut num den + T) = T / (Scut num den + T) := by
      field_simp; ring
    rw [e]
    calc T / (Scut num den + T) ≤ T / Scut num den := div_le_div_of_nonneg_left hT0 hSc0 (by linarith)
      _ ≤ 1 / 2 ^ 97 := by rw [div_le_iff₀ hSc0]; linarith
  set δ : ℝ := 1 / 2 ^ 105 + 1 / 2 ^ 125
  set η : ℝ := 1 / 2 ^ 86
  set V := Vr num den
  let ψ : ℤ → ℝ := fun y => 3 / 2 * ((16382 : ℕ) + 2 : ℝ) ^ 2 * η ^ 2 * DV num den y +
    (if 88 * V < (y : ℝ) ^ 2 then ((16382 : ℕ) + 2 : ℝ) * δ else ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73)
  have hψ : ∀ y ∈ Wn num den, DV num den y * psiN (16382 + 2) (PV (blk num den) y / DV num den y) ≤ ψ y := by
    intro y hy
    obtain ⟨hup, hlo⟩ := h.point hT0 hTle hZ hy
    have hn : ((16382 : ℕ) : ℝ) * η ≤ 1 := by norm_num [η]
    by_cases ht : 88 * V < (y : ℝ) ^ 2
    · have := psi_point_lin 16382 (hD y) (hP0 y) hup (by positivity) hn hlo (by positivity)
      simp only [ψ, if_pos ht]; exact this
    · have := psi_point_quad 16382 (hD y) (hP0 y) hup (by positivity) hn hlo
      simp only [ψ, if_neg ht]
      have hDlow : 1 / 2 ^ 73 ≤ DV num den y := by
        rw [DV_eq]
        have hg : 1 / 2 ^ 64 ≤ gau V y := exp_neg44.trans (gau_ge_of hV (t := 44) (by push Not at ht; linarith))
        rw [le_div_iff₀ hZ0]
        calc 1 / 2 ^ 73 * ∑' z : ℤ, gau (Vr num den) z ≤ 1 / 2 ^ 73 * 512 := by gcongr
          _ = 1 / 2 ^ 64 := by norm_num
          _ ≤ gau V y := hg
      have hq : ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 / DV num den y ≤ ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73 := by
        rw [div_le_iff₀ (hD y)]
        have : 0 ≤ ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 := by positivity
        calc ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 = ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73 * (1 / 2 ^ 73) := by
              field_simp
          _ ≤ ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73 * DV num den y := by gcongr
      linarith
  have hW : ((Wn num den).card : ℝ) ≤ 511 := by
    unfold Wn; rw [Int.card_Icc]
    have : ((Gc num den : ℤ) + 1 - -(Gc num den : ℤ)).toNat = 2 * Gc num den + 1 := by omega
    rw [this]; push_cast
    have : (Gc num den : ℝ) ≤ 255 := by exact_mod_cast (@Gc_le num den)
    linarith
  have hsumψ : ∑ y ∈ Wn num den, ψ y ≤ 3 / 2 * ((16382 : ℕ) + 2 : ℝ) ^ 2 * η ^ 2 +
      (((16382 : ℕ) + 2 : ℝ) * δ * 118 + ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73 * 511) := by
    simp only [ψ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.D_sum]
    have hD1 : Scut num den / ∑' z : ℤ, gau (Vr num den) z ≤ 1 := by rw [div_le_one hZ0]; exact hZSc
    have hb0 : 0 ≤ ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73 := by positivity
    have hx0 : 0 ≤ ((16382 : ℕ) + 2 : ℝ) * δ := by positivity
    have hpt : ∀ y ∈ Wn num den, (if 88 * V < (y : ℝ) ^ 2 then ((16382 : ℕ) + 2 : ℝ) * δ
        else ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73) ≤
        ((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73 + ((16382 : ℕ) + 2 : ℝ) * δ * (if 88 * V < (y : ℝ) ^ 2 then (1 : ℝ) else 0) := by
      intro y _; split_ifs <;> linarith
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
    have hfar := h.far_count
    have : 3 / 2 * ((16382 : ℕ) + 2 : ℝ) ^ 2 * η ^ 2 * (Scut num den / ∑' z : ℤ, gau (Vr num den) z) ≤
        3 / 2 * ((16382 : ℕ) + 2 : ℝ) ^ 2 * η ^ 2 := by
      apply mul_le_of_le_one_right (by positivity) hD1
    have h1 : ((Wn num den).card : ℝ) * (((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73) ≤
        511 * (((16382 : ℕ) + 2 : ℝ) ^ 2 / 2 * δ ^ 2 * 2 ^ 73) := by gcongr
    have h2 : ((16382 : ℕ) + 2 : ℝ) * δ * ∑ y ∈ Wn num den, (if 88 * V < (y : ℝ) ^ 2 then (1 : ℝ) else 0) ≤
        ((16382 : ℕ) + 2 : ℝ) * δ * 118 := by gcongr
    linarith
  have hε : ∑ y ∈ Wn num den, ψ y + ((16382 : ℕ) + 1 : ℝ) * (1 / 2 ^ 97) ≤
      ((16382 : ℕ) + 1 : ℝ) * (87 / 100 / 2 ^ 96) := by
    refine (add_le_add hsumψ le_rfl).trans ?_
    norm_num [δ, η]
  have hsa := sa_le 16382 (Wn num den) (PV (blk num den)) (DV num den) hD hP0 (fun y hy => h.PV_out hy)
    h.PV_sum ψ hψ (1 / 2 ^ 97) hτ (87 / 100 / 2 ^ 96) hε
  refine ⟨?_, fun y => ?_⟩
  · have e : ((16382 + 2 : ℕ) : ℝ) = 16384 := by norm_num
    rw [e] at hsa; exact hsa
  · by_cases hy : y ∈ Wn num den
    · have := (h.point hT0 hTle hZ hy).1
      calc PV (blk num den) y ≤ DV num den y * (1 + 1 / 2 ^ 86) := this
        _ ≤ DV num den y * (1 + 1 / 2 ^ 23) := by
            apply mul_le_mul_of_nonneg_left _ (hD y).le; norm_num
        _ = (1 + 1 / 2 ^ 23) * DV num den y := by ring
    · rw [h.PV_out hy]; have := hD y; positivity

end Rime.Lemmas.Sampler.Analysis
