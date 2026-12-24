import Rime.Proof.Lemmas.Gaussian.RsdEnMean

open Finset

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 20000

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball card_ball)

lemma markov (τ : ℕ) (hτ : τ ≤ 256) (FILT : ℤ) :
    (((ball τ).filter fun c => ¬ Adm FILT c).card : ℝ) * (2 * FILT + 1) * 255 ≤
      (ball τ).card * (τ * (τ - 1) * 254 : ℕ) := by
  have hmean := enMean τ hτ
  have hnn : ∀ c ∈ ball τ, 0 ≤ EnZ c := fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbad : ∀ c ∈ (ball τ).filter (fun c => ¬ Adm FILT c), 2 * FILT + 1 ≤ EnZ c := by
    intro c hc
    have := (mem_filter.1 hc).2
    rw [admIff] at this; omega
  have h1 : (((ball τ).filter fun c => ¬ Adm FILT c).card : ℤ) * (2 * FILT + 1) ≤ ∑ c ∈ ball τ, EnZ c := by
    calc (((ball τ).filter fun c => ¬ Adm FILT c).card : ℤ) * (2 * FILT + 1)
        = ∑ c ∈ (ball τ).filter (fun c => ¬ Adm FILT c), (2 * FILT + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ (ball τ).filter (fun c => ¬ Adm FILT c), EnZ c := Finset.sum_le_sum hbad
      _ ≤ ∑ c ∈ ball τ, EnZ c := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c hc _ => hnn c hc
  have h2 : (((ball τ).filter fun c => ¬ Adm FILT c).card : ℤ) * (2 * FILT + 1) * 255 ≤
      (ball τ).card * (τ * (τ - 1) * 254 : ℕ) := by rw [← hmean]; linarith
  exact_mod_cast h2

theorem admProb_of (S : SetC) (pa : ℝ) (hτ : S.WC ≤ 256) (hF : 0 ≤ S.FILT)
    (hnum : ((S.WC * (S.WC - 1) * 254 : ℕ) : ℝ) ≤ (1 - pa) * (2 * S.FILT + 1) * 255) : AdmProb S pa := by
  have h := markov S.WC hτ S.FILT
  unfold AdmProb
  generalize ((ball S.WC).filter fun c => ¬ Adm S.FILT c).card = bad at h ⊢
  generalize (ball S.WC).card = B at h ⊢
  have hF' : (0 : ℝ) < 2 * S.FILT + 1 := by have : (0 : ℝ) ≤ S.FILT := by exact_mod_cast hF
                                            linarith
  have hB : (0 : ℝ) ≤ B := by positivity
  have h2 : (B : ℝ) * ((S.WC * (S.WC - 1) * 254 : ℕ) : ℝ) ≤ B * ((1 - pa) * (2 * S.FILT + 1) * 255) :=
    mul_le_mul_of_nonneg_left hnum hB
  have h3 : (bad : ℝ) * ((2 * S.FILT + 1) * 255) ≤ ((1 - pa) * B) * ((2 * S.FILT + 1) * 255) := by
    calc (bad : ℝ) * ((2 * S.FILT + 1) * 255) = bad * (2 * S.FILT + 1) * 255 := by ring
      _ ≤ _ := h
      _ ≤ _ := h2
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

theorem admProb65 : AdmProb s65 0.428 :=
  admProb_of s65 0.428 (by decide) (by decide) (by simp only [s65]; norm_num)

theorem admProb87 : AdmProb s87 0.420 :=
  admProb_of s87 0.420 (by decide) (by decide) (by simp only [s87]; norm_num)

end Rime.Lemmas.Energy
