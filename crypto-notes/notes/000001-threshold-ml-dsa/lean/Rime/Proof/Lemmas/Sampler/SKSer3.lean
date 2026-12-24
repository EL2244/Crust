import Rime.Proof.Lemmas.Sampler.SKSer2

open scoped BigOperators Nat
open Finset PowerSeries

namespace Rime.Lemmas.Sampler.S.K
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem chiD_mul_nat (D q : ℕ) : (chiD D (2 ^ D * (q : ℤ)) : ℝ) = (-1) ^ q := by
  rw [chiD_mul]
  rcases Nat.even_or_odd q with h | h
  · rw [if_pos (by exact_mod_cast (even_iff_two_dvd.1 h)), h.neg_one_pow]; simp
  · have : ¬ (2 : ℤ) ∣ (q : ℤ) := by
      rw [← even_iff_two_dvd, Int.even_coe_nat]; exact Nat.not_even_iff_odd.2 h
    rw [if_neg this, h.neg_one_pow]; simp

theorem sum_class (D σ K : ℕ) (hσ : σ < 2 ^ D) (G : ℕ → PowerSeries ℝ)
    (hG : ∀ z : ℕ, ¬ (2 : ℤ) ^ D ∣ (z : ℤ) - σ → G z = 0) :
    ∑ q ∈ range K, G (σ + 2 ^ D * q) = ∑ z ∈ range (σ + 2 ^ D * K), G z := by
  have hinj : Function.Injective fun q : ℕ => σ + 2 ^ D * q := by
    intro a b h; simp only at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos D) (by omega)
  rw [show (∑ q ∈ range K, G (σ + 2 ^ D * q)) = ∑ z ∈ (range K).map ⟨_, hinj⟩, G z from
    (Finset.sum_map (range K) ⟨_, hinj⟩ G).symm]
  refine Finset.sum_subset (fun z hz => ?_) (fun z hz hz' => ?_)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hz
    have := Finset.mem_range.1 hq
    rw [Finset.mem_range]
    have : 2 ^ D * q < 2 ^ D * K := Nat.mul_lt_mul_of_pos_left this (by positivity)
    simp only [Function.Embedding.coeFn_mk]; omega
  · apply hG
    rintro ⟨q, hq⟩
    apply hz'
    have hz1 := Finset.mem_range.1 hz
    have hp : (0 : ℤ) < 2 ^ D := by positivity
    have hq0 : 0 ≤ q := by
      by_contra h
      have : (2 : ℤ) ^ D * q ≤ -(2 ^ D) := by nlinarith
      have : ((σ : ℕ) : ℤ) < 2 ^ D := by exact_mod_cast hσ
      omega
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
    have hz2 : z = σ + 2 ^ D * t := by
      have : (z : ℤ) = σ + 2 ^ D * (t : ℤ) := by linarith
      exact_mod_cast this
    rw [Finset.mem_map]
    refine ⟨t, Finset.mem_range.2 ?_, by simp [hz2]⟩
    by_contra ht
    have : 2 ^ D * K ≤ 2 ^ D * t := Nat.mul_le_mul_left _ (Nat.le_of_not_lt ht)
    omega

theorem rep_os (w N : ℕ) (m : List ℕ) (b D σ : ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) (hD : D ≤ 5) (hσ : σ < 2 ^ D) :
    Rep w (N + 1) (osP w N m b D σ) (osT N m b D σ)
      ((((2 ^ nbK m b D * N ! : ℕ) : ℝ) / 2 ^ D) • OS m b D σ) := by
  refine (rep_ses w N _ _ _ _ _).congr ?_
  set μ := mu m b D
  set E : ℕ → PowerSeries ℝ := fun z => eS (2 ^ b * (2 * (z : ℝ) - (μ : ℝ)))
  set G : ℕ → PowerSeries ℝ := fun z => ((cnt m b D (z : ℤ) : ℝ) * (chiD D ((z : ℤ) - σ) : ℝ)) • E z
  have hK : osK m b D = μ / 2 ^ D + 1 := by
    have : osK m b D = Nat.succ (Nat.div (muK m b D) (Nat.pow 2 D)) := rfl
    rw [this, muK_eq]; rfl
  have hL : μ + 1 ≤ σ + 2 ^ D * (μ / 2 ^ D + 1) := by
    have := Nat.lt_mul_div_succ μ (show 0 < 2 ^ D by positivity)
    omega
  have hl : ∑ i ∈ range (osK m b D), ((-1 : ℝ) ^ i * (osC m b D σ i : ℝ)) • eS ((osU b D σ i : ℝ) - (osV m b D : ℝ)) =
      ∑ q ∈ range (osK m b D), G (σ + 2 ^ D * q) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : osC m b D σ q = dig 80 (cntP m b D) (σ + 2 ^ D * q) := rfl
    have e2 : osU b D σ q = 2 ^ (b + 1) * (σ + 2 ^ D * q) := rfl
    have e3 : osV m b D = 2 ^ b * muK m b D := rfl
    rw [e1, e2, e3, cnt_dig m b D hm hD, muK_eq]
    simp only [G, E]
    have e4 : ((σ + 2 ^ D * q : ℕ) : ℤ) - σ = 2 ^ D * (q : ℤ) := by push_cast; ring
    rw [e4, chiD_mul_nat]
    congr 1
    · ring
    · congr 1; push_cast; ring
  rw [hl, hK, sum_class D σ _ hσ G (fun z hz => by simp only [G]; rw [chiD_of_not_dvd D hz]; simp)]
  unfold OS
  rw [ex_eq_sum, smul_smul, Finset.smul_sum]
  have hsub : range (μ + 1) ⊆ range (σ + 2 ^ D * (μ / 2 ^ D + 1)) :=
    fun x hx => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) hL)
  rw [← Finset.sum_subset hsub (fun z hz hz' => ?_), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [G, E, smul_smul, nbK_eq]
    congr 1
    push_cast
    field_simp
  · have hz : μ < z := by simpa using hz'
    simp only [G]
    rw [cnt_eq_zero m b D z (Or.inr (by exact_mod_cast hz))]
    simp

end Rime.Lemmas.Sampler.S.K
