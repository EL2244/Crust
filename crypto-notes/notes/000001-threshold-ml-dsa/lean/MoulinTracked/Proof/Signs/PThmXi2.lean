import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

lemma not_even_two_mul_add_one (k : ℕ) : ¬ Even (2 * k + 1) := by
  rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k

def T12 (K1 T2 : Finset ℕ) : Finset ℕ := K1.image (2 * ·) ∪ T2.image (2 * · + 1)

lemma T12_disj (K1 T2 : Finset ℕ) : Disjoint (K1.image (2 * ·)) (T2.image (2 * · + 1)) := by
  rw [Finset.disjoint_left]
  intro m h1 h2
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h1
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h2
  omega

lemma sum_T12 {M : Type} [AddCommMonoid M] (K1 T2 : Finset ℕ) (f : ℕ → M) :
    ∑ m ∈ T12 K1 T2, f m = ∑ k ∈ K1, f (2 * k) + ∑ k ∈ T2, f (2 * k + 1) := by
  unfold T12
  rw [Finset.sum_union (T12_disj K1 T2), Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun a _ b _ h => by omega)]

lemma mem_T12 {K1 T2 : Finset ℕ} {m : ℕ} (h : m ∈ T12 K1 T2) :
    (Even m ∧ m / 2 ∈ K1) ∨ (¬ Even m ∧ m / 2 ∈ T2) := by
  unfold T12 at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    left; refine ⟨even_two_mul k, ?_⟩
    have : 2 * k / 2 = k := by omega
    rw [this]; exact hk
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    right; refine ⟨not_even_two_mul_add_one k, ?_⟩
    have : (2 * k + 1) / 2 = k := by omega
    rw [this]; exact hk

end MoulinTracked.Proof.Signs
