import Moulin.Proof.Renyi.NumSpec

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi.Num.L4

lemma sum_even (f : ℕ → ℝ) (hf : ∀ k, Odd k → f k = 0) (j : ℕ) :
    ∑ k ∈ range (2 * j + 1), f k = ∑ i ∈ range (j + 1), f (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hf (2 * j + 1) ⟨j, rfl⟩, sum_range_succ _ (j + 1), add_zero, show 2 * j + 1 + 1 = 2 * (j + 1) by ring]

lemma k2_nonneg {p : ℕ} (hp : 1 ≤ p) (m : ℕ) : (0 : ℚ) ≤ k2 p m := by
  have : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (1 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  unfold k2 k1 theta nu2
  split_ifs <;> positivity

lemma reindex (Φ : ℕ → ℕ → ℝ) (A T : Finset (ℕ × ℕ))
    (h0 : ∀ r K, Odd K ∨ K < 4 * r → Φ r K = 0) (hT : ∀ x ∈ T, (x.1, 2 * x.2) ∈ A)
    (hA : ∀ r j, (r, 2 * j) ∈ A → 2 * r ≤ j → (r, j) ∈ T) :
    ∑ a ∈ A, Φ a.1 a.2 = ∑ x ∈ T, Φ x.1 (2 * x.2) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.1, 2 * x.2)) T := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  rw [← sum_image (f := fun a : ℕ × ℕ => Φ a.1 a.2) hinj]
  refine (sum_subset (fun a ha => ?_) fun a ha hn => h0 _ _ ?_).symm
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    exact hT x hx
  · by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.1 hc.1
    have e : a = (a.1, 2 * j) := Prod.ext rfl (by omega)
    exact hn (mem_image.2 ⟨(a.1, j), hA _ _ (e ▸ ha) (by have := hc.2; omega), e.symm⟩)

end Moulin.Proof.Renyi.Num.L4
