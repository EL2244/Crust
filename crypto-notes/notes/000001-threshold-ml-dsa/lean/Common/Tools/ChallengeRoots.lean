import Common.Tools.ChallengeSet
/-! # The roots of X^256 + 1 with positive imaginary part

Every root or its conjugate has positive imaginary part, there are at most 128 such roots, and `|c(ζ)|²` does not change
under conjugation. -/

open Finset
open scoped Classical ComplexConjugate

namespace Common.Challenge.Roots

/-! ## The 128 slots -/

/-- One root of X^256 + 1 from each conjugate pair. -/
noncomputable def upperRoots : Finset ℂ :=
  {ζ ∈ Polynomial.nthRootsFinset 256 (-1 : ℂ) | 0 < ζ.im}

theorem mem_upperRoots {ζ : ℂ} : ζ ∈ upperRoots ↔ ζ ^ 256 = -1 ∧ 0 < ζ.im := by
  simp [upperRoots, Polynomial.mem_nthRootsFinset]

theorem conj_root {ζ : ℂ} (h : ζ ^ 256 = -1) : (conj ζ) ^ 256 = -1 := by
  rw [← map_pow, h]; simp

theorem root_im_ne_zero {ζ : ℂ} (h : ζ ^ 256 = -1) : ζ.im ≠ 0 := by
  intro h0
  have h1 : ζ = (ζ.re : ℂ) := by
    apply Complex.ext <;> simp [h0]
  rw [h1] at h
  have h2 : ζ.re ^ 256 = -1 := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ ζ.re ^ 256 := by positivity
  linarith

theorem root_cover {ζ : ℂ} (h : ζ ^ 256 = -1) : ζ ∈ upperRoots ∨ conj ζ ∈ upperRoots := by
  rcases lt_or_gt_of_ne (root_im_ne_zero h) with h1 | h1
  · right; exact mem_upperRoots.2 ⟨conj_root h, by simpa using h1⟩
  · left; exact mem_upperRoots.2 ⟨h, h1⟩

theorem card_upperRoots_le : #upperRoots ≤ 128 := by
  have hall : #(Polynomial.nthRootsFinset 256 (-1 : ℂ)) ≤ 256 := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 256 (-1 : ℂ))
  have hinj : #(upperRoots.image (fun ζ : ℂ => conj ζ)) = #upperRoots :=
    card_image_of_injective _ (starRingEnd ℂ).injective
  have hdis : Disjoint upperRoots (upperRoots.image (fun ζ : ℂ => conj ζ)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz'
    have a := (mem_upperRoots.1 hz).2
    have b := (mem_upperRoots.1 hw).2
    simp at a
    linarith
  have hsub : upperRoots ∪ upperRoots.image (fun ζ : ℂ => conj ζ) ⊆
      Polynomial.nthRootsFinset 256 (-1 : ℂ) := by
    intro z hz
    rw [Polynomial.mem_nthRootsFinset (by norm_num)]
    rcases mem_union.1 hz with hz | hz
    · exact (mem_upperRoots.1 hz).1
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      exact conj_root (mem_upperRoots.1 hw).1
  have := card_le_card hsub
  rw [card_union_of_disjoint hdis, hinj] at this
  omega

/-! ## The real instantiation is invariant under conjugation -/

theorem evalAt_conj (c : Fin 256 → ℤ) (ζ : ℂ) : evalAt c (conj ζ) = conj (evalAt c ζ) := by
  simp [evalAt, map_sum]

/-- |c(conj ζ)|² = |c(ζ)|² for integer c. -/
theorem spec_conj (c : Fin 256 → ℤ) (ζ : ℂ) : spec c (conj ζ) = spec c ζ := by
  simp [spec, evalAt_conj]

end Common.Challenge.Roots
