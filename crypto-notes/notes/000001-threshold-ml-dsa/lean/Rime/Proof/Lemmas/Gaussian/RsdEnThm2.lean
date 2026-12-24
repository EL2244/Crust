import Rime.Proof.Lemmas.Gaussian.RsdEnBnd
import Rime.Proof.Lemmas.Gaussian.RsdEnLink
import Rime.Proof.Lemmas.Gaussian.RsdEnThm

open Finset Matrix

set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
open Common.Smoothing (nega rmul)
open Rime.Lemmas.Hybrids.C (Q cR conj shr ONE)

lemma sqrt254 (E : ℝ) (h0 : 0 ≤ E) (h : E ≤ 2 ^ 18) : √(254 * E) ≤ 8160 := by
  rw [Real.sqrt_le_left (by norm_num)]; nlinarith

lemma kc_facts (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) (hlam : 0 < P.lam)
    (hrow : 0 < P.off + P.S.CAP * P.lam * ONE) (hW : P.S.WC ≤ 64) (hK : keyCheck P N1 N2) :
    P.lam * meanZ P.S.WC (2 ^ 88 / P.nom) (gW P N1 N2) ≤ -P.off ∧
      0 ≤ P.S.CAP * ONE - meanZ P.S.WC (2 ^ 88 / P.nom) (gW P N1 N2) ∧
      shr (2 * P.S.E0 * offZ (2 ^ 88 / P.nom) (gW P N1 N2)) 20 <
        (P.S.CAP * ONE - meanZ P.S.WC (2 ^ 88 / P.nom) (gW P N1 N2)) *
        (P.S.CAP * ONE - meanZ P.S.WC (2 ^ 88 / P.nom) (gW P N1 N2)) := by
  obtain ⟨-, -, h1, h2⟩ := hK
  have hb := logMgfW_nonneg P.S.WC (by omega) P.cut
    (Array.ofFn (n := 128) fun j => shr (P.lam * UZ (2 ^ 88 / P.nom) (gW P N1 N2) j) 10)
  have hm : P.lam * meanZ P.S.WC (2 ^ 88 / P.nom) (gW P N1 N2) ≤ -P.off := by linarith
  refine ⟨hm, ?_, h2⟩
  have : P.lam * meanZ P.S.WC (2 ^ 88 / P.nom) (gW P N1 N2) < P.lam * (P.S.CAP * ONE) := by nlinarith
  have := lt_of_mul_lt_mul_left this hlam.le
  linarith

theorem lemB2 (P : KP) : LemB2 P := by
  intro hnom hnom' hlam hrow hcap hE0 hW2 hW hE0b ha1 ha2 _ N1 N2 hK c hc
  obtain ⟨_, hroom, htest⟩ := kc_facts P N1 N2 hlam hrow hW hK
  set inv := 2 ^ 88 / P.nom
  set g := gW P N1 N2
  have hEpos : 0 < P.S.E0 := by
    rw [hE0]; have h2 : (2 : ℤ) ≤ P.S.WC := by exact_mod_cast hW2
    have h3 : (0 : ℤ) < (P.S.WC : ℤ) - 1 := by linarith
    positivity
  have hcore := capCore P.S.WC P.S.E0 (P.S.CAP * ONE - meanZ P.S.WC inv g) inv g hEpos hroom htest c hc
  have hEn : (EnZ c : ℝ) ≤ P.S.E0 := by
    have := enBound P.S.WC c hc; rw [← hE0] at this; exact_mod_cast this
  have hER : (0 : ℝ) < P.S.E0 := by exact_mod_cast hEpos
  have hEn0 : (0 : ℝ) ≤ EnZ c := by exact_mod_cast (Finset.sum_nonneg fun _ _ => sq_nonneg _ : (0 : ℤ) ≤ EnZ c)
  have hr1 : √((EnZ c : ℝ) / P.S.E0) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact div_le_one_of_le₀ hEn hER.le
  have hs := sqrt254 P.S.E0 hER.le (by exact_mod_cast hE0b)
  have hRR : (0 : ℝ) ≤ ((P.S.CAP * ONE - meanZ P.S.WC inv g : ℤ) : ℝ) := by exact_mod_cast hroom
  have hWr : (P.S.WC : ℝ) ≤ 64 := by exact_mod_cast hW
  have hX : Q (uR inv g) (cR c) ≤ P.S.CAP + 10 / 2 ^ 30 := by
    have hpos : (0 : ℝ) ≤ (((P.S.CAP * ONE - meanZ P.S.WC inv g : ℤ) : ℝ) + 1) / 2 ^ 30 + √(254 * (P.S.E0 : ℝ)) / 2 ^ 40 :=
      add_nonneg (div_nonneg (by linarith) (by positivity)) (div_nonneg (Real.sqrt_nonneg _) (by positivity))
    have := mul_le_mul_of_nonneg_right hr1 hpos
    have e : (((P.S.CAP * ONE - meanZ P.S.WC inv g : ℤ) : ℝ)) = P.S.CAP * 2 ^ 30 - meanZ P.S.WC inv g := by
      unfold ONE; push_cast; ring
    rw [e] at this hcore
    have : ((P.S.WC : ℝ) + √(254 * (P.S.E0 : ℝ))) / 2 ^ 40 ≤ 8224 / 2 ^ 40 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    have h1 : (P.S.WC : ℝ) / 2 ^ 40 + √(254 * (P.S.E0 : ℝ)) / 2 ^ 40 ≤ 9 / 2 ^ 30 := by
      rw [← add_div]; refine this.trans ?_; norm_num
    nlinarith
  have hgap := X_gap P N1 N2 c hnom hnom' ha1 ha2
  have hcapR : (P.S.CAP : ℝ) ≤ 8 := by exact_mod_cast hcap
  calc (Qint P N1 N2 c : ℝ) / P.nom ≤ Q (uR inv g) (cR c) * (1 + 1 / 2 ^ 27) := hgap
    _ ≤ (P.S.CAP + 10 / 2 ^ 30) * (1 + 1 / 2 ^ 27) := by gcongr
    _ ≤ _ := by nlinarith

end Rime.Lemmas.Energy
