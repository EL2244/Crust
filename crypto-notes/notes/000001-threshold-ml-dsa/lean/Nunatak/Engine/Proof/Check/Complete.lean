import Nunatak.Engine.Proof.Check.Steps
/-! # The proof is complete

If every relation holds, the summed shares of each level follow the level's polynomial, so the claim after each point is
the inner product of the folded vectors, and the final test holds. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial

section Complete
variable {E K : Type} [Field E] [CommRing K]

/-- If the relations hold, every lane's gap is zero. -/
theorem gap_zero (φ : K →+* E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w : ℕ → E) (hh : Holds pr u v l₁ l₂) {x : ℕ}
    (hx : x < 16) : gap φ pr u v l₁ l₂ w x = 0 :=
  sum_eq_zero fun j hj => by rw [hh x hx j (mem_range.1 hj), map_zero, mul_zero]

theorem honest_at (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w st₁ : ℕ → E) (pv : E)
    (pts : Fin 5 → E) (k : ℕ) (hk : k < 5) {y : ℕ} (hy : Sent pr.sum k y) :
    sumS pr st₁ (level φ nd pr u v l₁ l₂ w st₁ pv pts) k y = value φ nd pr u v w st₁ pv pts k (nd y) :=
  honest_sum φ nd pr u v l₁ l₂ w st₁ pv pts ⟨k, hk⟩ hy

theorem complete : Complete := by
  intro E K _ _ φ nd hnd pr hfit u v l₁ l₂ hh w st₁ pv pts
  set msgs := level φ nd pr u v l₁ l₂ w st₁ pv pts with hmsgs
  have hW : ∀ k, 1 ≤ k → k ≤ 4 → 2 * width pr.sum k < 2 ^ 16 := fun k h1 h4 => hfit k (by simp; omega)
  have hpos : ∀ k, 1 ≤ width pr.sum k := width_pos pr.sum
  -- level 0
  have h1 : cs φ nd pr l₁ l₂ w st₁ msgs pts 1 = inner φ nd pr u v w pts 1 := by
    have hi31 : Set.InjOn nd (Icc 1 31) := injOn_Icc hnd (by norm_num)
    have hi16 : Set.InjOn nd (Icc 1 16) := injOn_Icc hnd (by norm_num)
    have hS : ∀ y ∈ Icc 1 31, sumS₀ φ pr l₁ l₂ w st₁ msgs y = (G₀ φ nd pr u v w).eval (nd y) := by
      intro y hy
      simp only [mem_Icc] at hy
      by_cases h16 : y ≤ 16
      · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
        rw [G₀_gap φ nd pr u v l₁ l₂ w _ _ hi16 (by omega), gap_zero φ pr u v l₁ l₂ w hh (by omega), add_zero]
        rfl
      · have hs : Sent pr.sum 0 y := by simp [Sent]; omega
        simp only [sumS₀, shares₀, if_neg h16]
        rw [← value_zero φ nd pr u v w st₁ pv pts]
        exact honest_at φ nd pr u v l₁ l₂ w st₁ pv pts 0 (by norm_num) hs
    show takeAt nd 1 31 (sumS₀ φ pr l₁ l₂ w st₁ msgs) (pt pts 0) = _
    rw [takeAt_congr nd 1 31 hS, takeAt_poly nd 1 31 _ hi31 (G₀_natDegree φ nd pr u v w hi16) (by norm_num),
      inner_one']
  -- levels 1 to 3
  have hstep : ∀ k, k ≤ 2 → cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1) = inner φ nd pr u v w pts (k + 1) →
      cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 2) = inner φ nd pr u v w pts (k + 2) := by
    intro k hk ih
    have hL := hpos (k + 1)
    have hi : Set.InjOn nd (Icc 1 (2 * width pr.sum (k + 1) - 1)) := injOn_Icc hnd (by have := hW (k + 1) (by omega) (by omega); omega)
    have hiL : Set.InjOn nd (Icc 1 (width pr.sum (k + 1))) := injOn_Icc hnd (by have := hW (k + 1) (by omega) (by omega); omega)
    set G := Gmid nd (width pr.sum (k + 1)) (blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)))
      (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1 with hG
    have hval : ∀ y, Sent pr.sum (k + 1) y → sumS pr st₁ msgs (k + 1) y = G.eval (nd y) := fun y hy => by
      rw [honest_at φ nd pr u v l₁ l₂ w st₁ pv pts (k + 1) (by omega) hy, value_mid φ nd pr u v w st₁ pv pts
        (by omega) (by omega)]
    have hsent : ∀ y, 1 ≤ y → y ≤ 2 * width pr.sum (k + 1) - 1 → y ≠ width pr.sum (k + 1) → Sent pr.sum (k + 1) y :=
      fun y h1 h2 h3 => by simp only [Sent, if_neg (show k + 1 ≠ 0 by omega), if_neg (show k + 1 ≠ 4 by omega)]; omega
    have hS : ∀ y ∈ Icc 1 (2 * width pr.sum (k + 1) - 1),
        sharesL (width pr.sum (k + 1)) (cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1)) (sumS pr st₁ msgs (k + 1)) y =
          G.eval (nd y) := by
      intro y hy
      simp only [mem_Icc] at hy
      refine sharesL_match nd _ hL G _ _ ?_ ?_ ?_
      · rw [ih]; exact Gmid_sum_inner φ nd pr u v w pts k hiL
      · intro m hm; simp only [mem_Icc] at hm; exact hval m (hsent m (by omega) (by omega) (by omega))
      · intro hne; exact hval y (hsent y (by omega) (by omega) hne)
    have hdeg : G.natDegree ≤ 2 * width pr.sum (k + 1) - 1 - 1 := by
      have := Gmid_natDegree nd _ (blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)))
        (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1 hiL
      omega
    show takeAt nd 1 (2 * width pr.sum (k + 1) - 1) (sharesL (width pr.sum (k + 1))
      (cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1)) (sumS pr st₁ msgs (k + 1))) (pt pts (k + 1)) = _
    rw [takeAt_congr nd _ _ hS, takeAt_poly nd _ _ G hi hdeg (by omega), inner_succ]
  have h4 : cs φ nd pr l₁ l₂ w st₁ msgs pts 4 = inner φ nd pr u v w pts 4 :=
    hstep 2 (by norm_num) (hstep 1 (by norm_num) (hstep 0 (by norm_num) h1))
  -- level 4 and the test
  have hL := hpos 4
  have hW4 := hW 4 (by norm_num) le_rfl
  have hi : Set.InjOn nd (Icc 0 (2 * width pr.sum 4)) := injOn_Icc hnd (by omega)
  have hiL : Set.InjOn nd (Icc 0 (width pr.sum 4)) := injOn_Icc hnd (by omega)
  set G := G₄ nd (width pr.sum 4) (vU φ nd pr u w pts 4).1 (vV φ nd pr v pts 4).1 (st₁ (offset pr.sum 4)) pv with hG
  have hval : ∀ y, Sent pr.sum 4 y → sumS pr st₁ msgs 4 y = G.eval (nd y) := fun y hy => by
    rw [honest_at φ nd pr u v l₁ l₂ w st₁ pv pts 4 (by norm_num) hy, value_four]
  have hsent : ∀ y, y ≤ 2 * width pr.sum 4 → y ≠ width pr.sum 4 → Sent pr.sum 4 y :=
    fun y h2 h3 => show y ≤ 2 * width pr.sum 4 ∧ y ≠ width pr.sum 4 from ⟨h2, h3⟩
  have hS : ∀ y ∈ Icc 0 (2 * width pr.sum 4),
      sharesL (width pr.sum 4) (cs φ nd pr l₁ l₂ w st₁ msgs pts 4) (sumS pr st₁ msgs 4) y = G.eval (nd y) := by
    intro y hy
    simp only [mem_Icc] at hy
    refine sharesL_match nd _ hL G _ _ ?_ ?_ ?_
    · rw [h4]; exact G₄_sum_inner φ nd pr u v w pv pts hiL _
    · intro m hm; simp only [mem_Icc] at hm; exact hval m (hsent m (by omega) (by omega))
    · intro hne; exact hval y (hsent y (by omega) hne)
  show (pair₁ φ nd pr u l₁ w st₁ pts).1 * (pair₂ φ nd pr v l₂ w msgs pv pts).1 =
    (pair₁ φ nd pr u l₁ w st₁ pts).2 + (pair₂ φ nd pr v l₂ w msgs pv pts).2
  have hdeg : G.natDegree ≤ 2 * width pr.sum 4 - 0 := by
    have := G₄_natDegree nd _ (vU φ nd pr u w pts 4).1 (vV φ nd pr v pts 4).1 (st₁ (offset pr.sum 4)) pv hiL
    omega
  rw [pair_fst_mul, pair_snd_sum, ← takeAt_eq, takeAt_congr nd _ _ hS, takeAt_poly nd _ _ G hi hdeg (by omega)]

end Complete
end Nunatak.Engine.Check
