import Rime.Proof.Lemmas.Hybrids.CDefs

open Finset Matrix
open scoped BigOperators

namespace Rime.Lemmas.Hybrids.C
open Rime.Lemmas.SampleInBall (ball weight mem_ball card_ball ball_nonempty sum_ball_prod support_mem_powersetCard)
open Common.Smoothing (nega rmul)

set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

lemma nega_apply (a : Fin 256 → ℝ) (i j : Fin 256) :
    nega a i j = if j ≤ i then a (i - j) else -a (i - j) := rfl

lemma neg_le_sub_iff {i j : Fin 256} (hj : j ≠ 0) : (-j ≤ i - j) ↔ i < j := by
  have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
  rw [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_neg', Fin.val_sub]
  have hi := i.isLt
  have hjl := j.isLt
  omega

lemma corr_term (g x : Fin 256 → ℝ) (i j : Fin 256) :
    x i * (nega g i j * x j) = nega x (i - j) (-j) * conj x (-j) * g (i - j) := by
  have e1 : i - j - -j = i := by rw [sub_neg_eq_add, sub_add_cancel]
  rw [nega_apply, nega_apply, e1]
  unfold conj
  by_cases hj : j = 0
  · subst hj
    simp
    ring
  · have hn : -j ≠ 0 := neg_ne_zero.2 hj
    rw [if_neg hn, neg_neg]
    by_cases h : i < j
    · have h1 : -j ≤ i - j := (neg_le_sub_iff hj).2 h
      have h2 : ¬ j ≤ i := not_le.2 h
      rw [if_pos h1, if_neg h2]
      ring
    · have h1 : ¬ (-j ≤ i - j) := fun h' => h ((neg_le_sub_iff hj).1 h')
      have h2 : j ≤ i := not_lt.1 h
      rw [if_neg h1, if_pos h2]
      ring

theorem corr_all (g x : Fin 256 → ℝ) : Q g x = ∑ m, rmul x (conj x) m * g m := by
  have lhs : Q g x = ∑ j, ∑ i, x i * (nega g i j * x j) := by
    unfold Q
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm
  have rhs : ∑ m, rmul x (conj x) m * g m = ∑ k, ∑ m, nega x m k * conj x k * g m := by
    unfold rmul
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  rw [lhs, rhs]
  symm
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256)) (fun k => ∑ m, nega x m k * conj x k * g m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.subRight j) (fun m => nega x m (Equiv.neg (Fin 256) j) *
    conj x (Equiv.neg (Fin 256) j) * g m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (corr_term g x i j).symm

lemma rho0 (x : Fin 256 → ℝ) : rmul x (conj x) 0 = ∑ k, x k ^ 2 := by
  unfold rmul
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256)) (fun k => x k ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply, nega_apply, conj, zero_sub]
  by_cases hk : k = 0
  · subst hk; simp; ring
  · have h1 : ¬ (k ≤ 0) := by
      intro h
      exact hk (le_antisymm h (Fin.zero_le _))
    rw [if_neg h1, if_neg hk]
    ring

lemma sum_sq_ball {w : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball w) : ∑ k, (cR c k) ^ 2 = w := by
  rw [mem_ball] at hc
  have : ∀ k, (cR c k) ^ 2 = if c k ≠ 0 then 1 else 0 := by
    intro k
    unfold cR
    rcases hc.1 k with h | h | h <;> simp [h]
  simp only [this, Finset.sum_boole]
  exact_mod_cast hc.2

theorem udet : Udet := by
  intro a k c j u _ hc hj hu
  rw [mem_ball] at hc
  set S : Finset (Fin 256) := univ.filter fun i => c i ≠ 0 with hS
  have hcard : S.card = k - 1 := hc.2
  have hsum : (nega a *ᵥ cR c) j = ∑ i ∈ S, nega a j i * cR c i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = 0 <;> simp [h, cR]
  have hne : ∀ i ∈ S, j - i ≠ 0 := by
    intro i hi h
    rw [sub_eq_zero] at h
    subst h
    simp [hS] at hi
    exact hi hj
  have hterm : ∀ i ∈ S, |nega a j i * cR c i| ≤ |a (j - i)| := by
    intro i _
    rw [abs_mul]
    have h1 : |nega a j i| = |a (j - i)| := by
      rw [nega_apply]; split_ifs <;> simp
    have h2 : |cR c i| ≤ 1 := by
      unfold cR; rcases hc.1 i with h | h | h <;> simp [h]
    rw [h1]
    exact mul_le_of_le_one_right (abs_nonneg _) h2
  calc |2 * (nega a *ᵥ cR c) j| = 2 * |∑ i ∈ S, nega a j i * cR c i| := by
        rw [hsum, abs_mul, abs_two]
    _ ≤ 2 * ∑ i ∈ S, |a (j - i)| := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ∑ i ∈ S, (u + max 0 (2 * |a (j - i)| - u)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          have := le_max_right 0 (2 * |a (j - i)| - u)
          linarith
    _ = (k - 1 : ℕ) * u + ∑ i ∈ S, max 0 (2 * |a (j - i)| - u) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ (k - 1 : ℕ) * u + ∑ m ∈ univ.erase 0, max 0 (2 * |a m| - u) := by
        gcongr
        rw [← Finset.sum_image (g := fun i => j - i) (f := fun m => max 0 (2 * |a m| - u))
          (fun x _ y _ h => sub_right_injective h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => le_max_left _ _
        intro m hm
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
        exact Finset.mem_erase.2 ⟨hne i hi, Finset.mem_univ _⟩

theorem Q_add_single {a : Fin 256 → ℝ} (ha : SA a) (x : Fin 256 → ℝ) (j : Fin 256) (e : ℝ) :
    Q a (x + Pi.single j e) = Q a x + 2 * e * (nega a *ᵥ x) j + e ^ 2 * a 0 := by
  have hT : (nega a)ᵀ = nega a := ha
  have h1 : x ⬝ᵥ (nega a *ᵥ Pi.single j e) = e * (nega a *ᵥ x) j := by
    rw [Matrix.dotProduct_mulVec, dotProduct_single, ← Matrix.mulVec_transpose, hT]
    ring
  have h2 : Pi.single j e ⬝ᵥ (nega a *ᵥ x) = e * (nega a *ᵥ x) j := by
    rw [single_dotProduct]
  have h3 : Pi.single j e ⬝ᵥ (nega a *ᵥ Pi.single j e) = e ^ 2 * a 0 := by
    have h4 : (nega a *ᵥ Pi.single j e) j = nega a j j * e := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [single_dotProduct, h4, nega_apply, if_pos le_rfl, sub_self]
    ring
  unfold Q
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, h3]
  ring

lemma cR_add_single (c : Fin 256 → ℤ) (j : Fin 256) (e : ℤ) :
    cR (c + Pi.single j e) = cR c + Pi.single j (e : ℝ) := by
  funext k
  unfold cR
  by_cases h : k = j
  · subst h; simp
  · simp [Pi.single_apply, h]

end Rime.Lemmas.Hybrids.C
