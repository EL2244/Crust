import Rime.Proof.Lemmas.Gaussian.RsdEnThm2

open Finset Matrix

set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
open Common.Smoothing (nega rmul)
open Rime.Lemmas.Hybrids.C (Q cR conj shr ONE Q_smul)

set_option maxHeartbeats 2000000 in
theorem lemE1 (P : KP) : LemE1 P := by
  intro hnom hnom' hlam hrow hcap hF hFE hE0 hW hE0b ha1 ha2 _ N1 N2 hK c hc hadm
  simp only
  obtain ⟨hm, hroom, htest⟩ := kc_facts P N1 N2 hlam hrow hW hK
  set inv := 2 ^ 88 / P.nom
  set g := gW P N1 N2
  set mean := meanZ P.S.WC inv g
  have hEpos : 0 < P.S.E0 := by linarith
  have hcore := capCore P.S.WC P.S.E0 (P.S.CAP * ONE - mean) inv g hEpos hroom htest c hc
  have hEn : (EnZ c : ℝ) ≤ 2 * P.S.FILT := by have := (admIff _ c).1 hadm; exact_mod_cast this
  have hER : (0 : ℝ) < P.S.E0 := by exact_mod_cast hEpos
  have hFR : (0 : ℝ) < P.S.FILT := by exact_mod_cast hF
  have hFER : (2 : ℝ) * P.S.FILT ≤ P.S.E0 := by exact_mod_cast hFE
  set r := √(2 * (P.S.FILT : ℝ) / P.S.E0) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by rw [hr, Real.sqrt_le_one]; exact div_le_one_of_le₀ hFER hER.le
  have hrEn : √((EnZ c : ℝ) / P.S.E0) ≤ r := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hEn hER.le)
  have hs := sqrt254 P.S.E0 hER.le (by exact_mod_cast hE0b)
  have hRR : (0 : ℝ) ≤ ((P.S.CAP * ONE - mean : ℤ) : ℝ) := by exact_mod_cast hroom
  have hWr : (P.S.WC : ℝ) ≤ 64 := by exact_mod_cast hW
  have hpos : (0 : ℝ) ≤ (((P.S.CAP * ONE - mean : ℤ) : ℝ) + 1) / 2 ^ 30 + √(254 * (P.S.E0 : ℝ)) / 2 ^ 40 :=
    add_nonneg (div_nonneg (by linarith) (by positivity)) (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hrEn hpos
  have e : (((P.S.CAP * ONE - mean : ℤ) : ℝ)) = P.S.CAP * 2 ^ 30 - mean := by unfold ONE; push_cast; ring
  rw [e] at hmul hcore hpos
  have hsmall : (P.S.WC : ℝ) / 2 ^ 40 + √(254 * (P.S.E0 : ℝ)) / 2 ^ 40 ≤ 9 / 2 ^ 30 := by
    rw [← add_div, div_le_iff₀ (by positivity)]; nlinarith
  set m : ℝ := -(P.off : ℝ) / (P.lam * 2 ^ 30) with hmdef
  have hlamR : (0 : ℝ) < P.lam := by exact_mod_cast hlam
  have hmR : (P.lam : ℝ) * mean ≤ -P.off := by exact_mod_cast hm
  have hmean : (mean : ℝ) / 2 ^ 30 ≤ m := by
    rw [hmdef, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hX : Q (uR inv g) (cR c) ≤ m + r * (P.S.CAP - m) + 10 / 2 ^ 30 := by
    have h1 : Q (uR inv g) (cR c) ≤ mean / 2 ^ 30 + P.S.WC / 2 ^ 40 +
        r * ((P.S.CAP * 2 ^ 30 - mean + 1) / 2 ^ 30 + √(254 * (P.S.E0 : ℝ)) / 2 ^ 40) := by linarith
    have h2 : (1 - r) * ((mean : ℝ) / 2 ^ 30) ≤ (1 - r) * m := mul_le_mul_of_nonneg_left hmean (by linarith)
    have h3 : r * (√(254 * (P.S.E0 : ℝ)) / 2 ^ 40) ≤ √(254 * (P.S.E0 : ℝ)) / 2 ^ 40 := by
      have : 0 ≤ √(254 * (P.S.E0 : ℝ)) / 2 ^ 40 := by positivity
      nlinarith
    have h4 : r * (1 / 2 ^ 30) ≤ 1 / 2 ^ 30 := by nlinarith
    have e2 : r * ((P.S.CAP * 2 ^ 30 - mean + 1) / 2 ^ 30 + √(254 * (P.S.E0 : ℝ)) / 2 ^ 40) =
        r * P.S.CAP - r * (mean / 2 ^ 30) + r * (1 / 2 ^ 30) + r * (√(254 * (P.S.E0 : ℝ)) / 2 ^ 40) := by ring
    rw [e2] at h1
    linarith [h2, h3, h4, hsmall]
  have hXcap : Q (uR inv g) (cR c) ≤ P.S.CAP + 10 / 2 ^ 30 := by
    have hcapR : (m : ℝ) ≤ P.S.CAP := by
      have : -(P.off : ℝ) < P.S.CAP * P.lam * 2 ^ 30 := by
        have := hrow; unfold ONE at this; have : (0 : ℝ) < P.off + P.S.CAP * P.lam * 2 ^ 30 := by exact_mod_cast this
        linarith
      rw [hmdef, div_le_iff₀ (by positivity)]; linarith
    have : (1 - r) * (m - P.S.CAP) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hgap := X_gap P N1 N2 c hnom hnom' ha1 ha2
  have hcapR8 : (P.S.CAP : ℝ) ≤ 8 := by exact_mod_cast hcap
  have hX0 : 0 ≤ Q (uR inv g) (cR c) := by
    rw [uR_gW, Q_smul, ← Qint_eq]
    have : (0 : ℝ) ≤ inv := by
      have : (0 : ℤ) ≤ inv := Int.ediv_nonneg (by positivity) hnom.le
      exact_mod_cast this
    have : (0 : ℝ) ≤ Qint P N1 N2 c := by exact_mod_cast Qint_nonneg P N1 N2 c ha1 ha2
    positivity
  calc (Qint P N1 N2 c : ℝ) / P.nom ≤ Q (uR inv g) (cR c) * (1 + 1 / 2 ^ 27) := hgap
    _ = Q (uR inv g) (cR c) + Q (uR inv g) (cR c) / 2 ^ 27 := by ring
    _ ≤ (m + r * (P.S.CAP - m) + 10 / 2 ^ 30) + (P.S.CAP + 10 / 2 ^ 30) / 2 ^ 27 := by gcongr
    _ ≤ _ := by linarith

theorem lemOne (P : KP) : LemOne P := by
  intro XE hnom hnom' hF hFb hW hXE0 hXE1 ha1 ha2 N1 N2 hK c hc hadm
  obtain ⟨-, hroom, htest⟩ := hK
  set inv := 2 ^ 88 / P.nom
  set g := gW P N1 N2
  set mean := meanZ P.S.WC inv g
  have hE : 0 < 2 * P.S.FILT := by linarith
  have htest' : shr (2 * (2 * P.S.FILT) * offZ inv g) 20 < (2 ^ 10 * XE - mean) * (2 ^ 10 * XE - mean) := by
    rw [show 2 * (2 * P.S.FILT) * offZ inv g = 4 * P.S.FILT * offZ inv g by ring]; exact htest
  have hcore := capCore P.S.WC (2 * P.S.FILT) (2 ^ 10 * XE - mean) inv g hE hroom.le htest' c hc
  have hEn : (EnZ c : ℝ) ≤ ((2 * P.S.FILT : ℤ) : ℝ) := by have := (admIff _ c).1 hadm; exact_mod_cast this
  have hER : (0 : ℝ) < ((2 * P.S.FILT : ℤ) : ℝ) := by exact_mod_cast hE
  have hr1 : √((EnZ c : ℝ) / ((2 * P.S.FILT : ℤ) : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact div_le_one_of_le₀ hEn hER.le
  have hF2 : (((2 * P.S.FILT : ℤ) : ℝ)) ≤ 2 ^ 18 := by
    push_cast; have : (P.S.FILT : ℝ) ≤ 2 ^ 17 := (by exact_mod_cast hFb); linarith
  have hs := sqrt254 (((2 * P.S.FILT : ℤ) : ℝ)) hER.le hF2
  have hRR : (0 : ℝ) < ((2 ^ 10 * XE - mean : ℤ) : ℝ) := by exact_mod_cast hroom
  have hWr : (P.S.WC : ℝ) ≤ 64 := by exact_mod_cast hW
  have hpos : (0 : ℝ) ≤ (((2 ^ 10 * XE - mean : ℤ) : ℝ) + 1) / 2 ^ 30 + √(254 * (((2 * P.S.FILT : ℤ) : ℝ))) / 2 ^ 40 :=
    add_nonneg (div_nonneg (by linarith) (by positivity)) (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hr1 hpos
  have e : (((2 ^ 10 * XE - mean : ℤ) : ℝ)) = 2 ^ 10 * XE - mean := by push_cast; ring
  rw [e] at hmul hcore
  have hX : Q (uR inv g) (cR c) ≤ XE / 2 ^ 20 + 10 / 2 ^ 30 := by
    have h1 : (P.S.WC : ℝ) / 2 ^ 40 + √(254 * (((2 * P.S.FILT : ℤ) : ℝ))) / 2 ^ 40 ≤ 9 / 2 ^ 30 := by
      rw [← add_div, div_le_iff₀ (by positivity)]; nlinarith
    have e2 : ((2 : ℝ) ^ 10 * XE - mean + 1) / 2 ^ 30 = XE / 2 ^ 20 - mean / 2 ^ 30 + 1 / 2 ^ 30 := by ring
    rw [e2] at hmul
    linarith
  have hgap := X_gap P N1 N2 c hnom hnom' ha1 ha2
  have hXE : (XE : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hXE1
  have hXE0' : (0 : ℝ) ≤ XE := by exact_mod_cast hXE0
  calc (Qint P N1 N2 c : ℝ) / P.nom ≤ Q (uR inv g) (cR c) * (1 + 1 / 2 ^ 27) := hgap
    _ ≤ (XE / 2 ^ 20 + 10 / 2 ^ 30) * (1 + 1 / 2 ^ 27) := by gcongr
    _ ≤ _ := by linarith

end Rime.Lemmas.Energy
