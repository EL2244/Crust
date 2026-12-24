import Rime.Proof.Lemmas.Hybrids.CE
import Rime.Proof.Lemmas.Hybrids.CT

open Finset Matrix

set_option maxRecDepth 8000

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball)

variable {nb : ℕ} {nom lam off : ℤ} {N1 : Fin 5 → Fin 256 → ℤ} {N2 : Fin 6 → Fin 256 → ℤ}

lemma CUTf_nonneg (i : ℕ) : 0 ≤ CUTf i := by
  unfold CUTf
  by_cases h : i < 48
  · interval_cases i <;> decide
  · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma passes_of (h : keyCheck2 nb nom lam off N1 N2 = true) :
    passes (checkP2 nom lam off) (gArr N1 N2) 56 = true := by
  simp only [keyCheck2, Bool.and_eq_true] at h; exact h.2

lemma inv_bounds (hnom : 0 < nom) :
    ((2 ^ 88 : ℤ) : ℝ) - nom < (((2 ^ 88 / nom : ℤ) : ℝ)) * nom ∧ (((2 ^ 88 / nom : ℤ) : ℝ)) * nom ≤ 2 ^ 88 := by
  have e := Int.mul_ediv_add_emod (2 ^ 88) nom
  have r0 := Int.emod_nonneg (2 ^ 88 : ℤ) hnom.ne'
  have r1 := Int.emod_lt_of_pos (2 ^ 88 : ℤ) hnom
  constructor
  · have : (2 ^ 88 : ℤ) - nom < (2 ^ 88 / nom) * nom := by nlinarith
    exact_mod_cast this
  · have : (2 ^ 88 / nom) * nom ≤ (2 ^ 88 : ℤ) := by nlinarith
    exact_mod_cast this

lemma X_eq (c : Fin 256 → ℤ) :
    Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) =
      (((2 ^ 88 / nom : ℤ) : ℝ) / 2 ^ 88) * Qw N1 N2 c := by
  rw [unitR_gArr, Q_smul, Qw_eq]

lemma X_le (hnom : 0 < nom) (hnom' : nom ≤ 2 ^ 60) (h : keyCheck2 nb nom lam off N1 N2 = true)
    (c : Fin 256 → ℤ) (hc : c ∈ ball 49) :
    Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) ≤ 4 + 7 / 2 ^ 30 := by
  have hinv : 0 < (checkP2 nom lam off).invNominal := by
    simp only [checkP2]
    have : (2 : ℤ) ^ 28 ≤ 2 ^ 88 / nom := by
      rw [Int.le_ediv_iff_mul_le hnom]; nlinarith
    linarith [show (0 : ℤ) < 2 ^ 28 by norm_num]
  have hE : energy c ≤ ((checkP2 nom lam off).energy : ℝ) := by
    have := energy_le_336 c hc
    simp only [checkP2]; push_cast; linarith
  have := passes_cap_gen _ _ 56 (by norm_num) (by simp [checkP2]) hinv (passes_of h) c hc hE
  refine this.trans ?_
  have hs : √(254 * ((checkP2 nom lam off).energy : ℝ)) ≤ 5355 := by
    simp only [checkP2]; rw [Real.sqrt_le_iff]; norm_num
  have hcap : ((checkP2 nom lam off).cap : ℝ) = 4 * 2 ^ 30 := by simp [checkP2, ONE]; norm_num
  rw [hcap]
  generalize √(254 * ((checkP2 nom lam off).energy : ℝ)) = s at hs ⊢
  have e : (4 * 2 ^ 30 + 1 : ℝ) / 2 ^ 30 = 4 + 1 / 2 ^ 30 := by field_simp
  rw [e]
  have : (49 + s) / 2 ^ 40 ≤ (49 + 5355) / 2 ^ 40 := by gcongr
  have : ((49 : ℝ) + 5355) / 2 ^ 40 ≤ 6 / 2 ^ 30 := by norm_num
  linarith

lemma X_nonneg (c : Fin 256 → ℤ) (hnom : 0 < nom) :
    0 ≤ Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) := by
  rw [X_eq]
  have : (0 : ℤ) ≤ 2 ^ 88 / nom := Int.ediv_nonneg (by norm_num) hnom.le
  have : (0 : ℝ) ≤ ((2 ^ 88 / nom : ℤ) : ℝ) := by exact_mod_cast this
  exact mul_nonneg (by positivity) (Qw_nonneg _ _ _)

lemma gap (hnom : 0 < nom) (hnom' : nom ≤ 2 ^ 60) (h : keyCheck2 nb nom lam off N1 N2 = true)
    (c : Fin 256 → ℤ) (hc : c ∈ ball 49) :
    Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) ≤ Qw N1 N2 c / nom ∧
      Qw N1 N2 c / nom ≤ Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) + 5 / 2 ^ 27 := by
  set X := Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) with hX
  have hXe := X_eq (nom := nom) (lam := lam) (off := off) (N1 := N1) (N2 := N2) c
  rw [← hX] at hXe
  obtain ⟨b1, b2⟩ := inv_bounds hnom
  set inv : ℝ := ((2 ^ 88 / nom : ℤ) : ℝ)
  have hnomR : (0 : ℝ) < nom := by exact_mod_cast hnom
  have hnomR' : (nom : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hnom'
  have hQ := Qw_nonneg N1 N2 c
  have hX0 := X_nonneg (N1 := N1) (N2 := N2) (lam := lam) (off := off) c hnom
  rw [← hX] at hX0
  have hX1 := X_le hnom hnom' h c hc
  rw [← hX] at hX1
  push_cast at b1
  have hinv0 : 0 < inv := by nlinarith
  constructor
  · rw [le_div_iff₀ hnomR, hXe]
    have e : inv / 2 ^ 88 * Qw N1 N2 c * nom = (inv * nom) * Qw N1 N2 c / 2 ^ 88 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right b2 hQ]
  ·
    have hQw : Qw N1 N2 c = X * 2 ^ 88 / inv := by rw [hXe]; field_simp
    rw [hQw, div_div, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 88 - 2 ^ 60 ≤ inv * nom := by linarith
    nlinarith

theorem keycheck2_line (hnom : 0 < nom) (hnom' : nom ≤ 2 ^ 60) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 64)
    (h : keyCheck2 nb nom lam off N1 N2 = true) :
    avgB 49 (fun c => Real.exp (lam * (Qw N1 N2 c / nom))) ≤ Real.exp (-(off / 2 ^ 30) + 1 / 2 ^ 13) := by
  have hinv : 0 < (checkP2 nom lam off).invNominal := by
    simp only [checkP2]
    have : (2 : ℤ) ^ 28 ≤ 2 ^ 88 / nom := by
      rw [Int.le_ediv_iff_mul_le hnom]; nlinarith
    linarith [show (0 : ℤ) < 2 ^ 28 by norm_num]
  obtain ⟨l, hl, hav⟩ := passes_line (checkP2 nom lam off) (gArr N1 N2) 56 (by norm_num) hinv
    (fun i => CUTf_nonneg i) (fun l hl => by
      simp only [checkP2, List.mem_singleton] at hl; subst hl; exact ⟨hl0, hl1⟩) (passes_of h)
  simp only [checkP2, List.mem_singleton] at hl
  subst hl
  have hl0' : (0 : ℝ) ≤ lam := by exact_mod_cast hl0
  have hl1' : (lam : ℝ) ≤ 64 := by exact_mod_cast hl1
  have hpt : ∀ c ∈ ball 49, Real.exp (lam * (Qw N1 N2 c / nom)) ≤
      Real.exp (1 / 2 ^ 18) * Real.exp (lam * Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c)) := by
    intro c hc
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    obtain ⟨g1, g2⟩ := gap hnom hnom' h c hc
    have : (lam : ℝ) * (Qw N1 N2 c / nom - Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c)) ≤
        64 * (5 / 2 ^ 27) := by
      have hd0 : 0 ≤ Qw N1 N2 c / nom - Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) := by linarith
      have hd1 : Qw N1 N2 c / nom - Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c) ≤ 5 / 2 ^ 27 := by linarith
      calc (lam : ℝ) * _ ≤ 64 * (Qw N1 N2 c / nom - Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c)) :=
            mul_le_mul_of_nonneg_right hl1' hd0
        _ ≤ 64 * (5 / 2 ^ 27) := by gcongr
    have : (64 : ℝ) * (5 / 2 ^ 27) ≤ 1 / 2 ^ 18 := by norm_num
    nlinarith
  calc avgB 49 (fun c => Real.exp (lam * (Qw N1 N2 c / nom)))
      ≤ avgB 49 (fun c => Real.exp (1 / 2 ^ 18) *
          Real.exp (lam * Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c))) := avgB_mono hpt
    _ = Real.exp (1 / 2 ^ 18) * avgB 49 (fun c =>
          Real.exp (lam * Q (unitR (checkP2 nom lam off) (gArr N1 N2) 56) (cR c))) := avgB_const_mul _ _ _
    _ ≤ Real.exp (1 / 2 ^ 18) * Real.exp (-(off / 2 ^ 30) + 1 / 2 ^ 14) := by
        gcongr
    _ ≤ _ := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num; linarith)

end Rime.Lemmas.Hybrids.C
