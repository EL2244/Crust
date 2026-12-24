import Nunatak.Engine.Proof.Check.Round
/-! # An honest prover on one false lane

A prover that computes its levels honestly on false relations leaves, at each level, a difference between the verifiers'
claim and the inner product of their vectors at one node alone. So the difference at a point that is no node is a nonzero
multiple of the one before. If the weighted gap of exactly one lane is not zero, the final test fails at all such points. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial

variable {E K : Type} [Field E] [CommRing K]

/-- Values that follow a polynomial except at one node take, at a point that is no node, another value than the polynomial. -/
theorem takeAt_off (nd : ℕ → E) (a b : ℕ) (G : E[X]) (h : Set.InjOn nd (Icc a b)) (hG : G.natDegree ≤ b - a) {S : ℕ → E}
    {y₀ : ℕ} (hy : y₀ ∈ Icc a b) (h0 : S y₀ ≠ G.eval (nd y₀)) (hS : ∀ y ∈ Icc a b, y ≠ y₀ → S y = G.eval (nd y)) {z : E}
    (hz : ∀ m ∈ Icc a b, z ≠ nd m) : takeAt nd a b S z ≠ G.eval z := by
  rw [← takeAt_poly nd a b G h hG ((mem_Icc.1 hy).1.trans (mem_Icc.1 hy).2) z]
  unfold takeAt
  rw [← add_sum_erase _ _ hy, ← add_sum_erase _ _ hy,
    sum_congr rfl fun y hy' => by rw [hS y (mem_erase.1 hy').2 (mem_erase.1 hy').1]]
  exact fun e => h0 (mul_left_cancel₀ (lag_ne_zero nd a b y₀ z h hy hz) (add_right_cancel e))
theorem sharesL_off (nd : ℕ → E) (L : ℕ) (hL : 1 ≤ L) (G : E[X]) {cl cl' : E} (S : ℕ → E)
    (hcl : ∑ m ∈ Icc 1 L, G.eval (nd m) = cl') (hS : ∀ m ∈ Icc 1 (L - 1), S m = G.eval (nd m)) (ne : cl ≠ cl') :
    sharesL L cl S L ≠ G.eval (nd L) := by
  rw [← sharesL_match nd L hL G cl' S hcl hS (fun h => absurd rfl h)]
  simp only [sharesL, if_true]
  exact fun e => ne (sub_left_injective e)

/-- **One false lane fails.** -/
theorem fails_one_lane (φ : K →+* E) (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) (pr : List ℕ) (hfit : Fits pr.sum)
    (u v l₁ l₂ : ℕ → K) (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E) (hp : ∀ k, ¬ IsNode nd (pts k)) {x₀ : ℕ} (hx : x₀ < 16)
    (h0 : gap φ pr u v l₁ l₂ w x₀ ≠ 0) (h1 : ∀ x < 16, x ≠ x₀ → gap φ pr u v l₁ l₂ w x = 0) :
    ¬ test (pair₁ φ nd pr u l₁ w st₁ pts) (pair₂ φ nd pr v l₂ w (level φ nd pr u v l₁ l₂ w st₁ pv pts) pv pts) := by
  set msgs := level φ nd pr u v l₁ l₂ w st₁ pv pts with hmsgs
  have hW : ∀ k, 1 ≤ k → k ≤ 4 → 2 * width pr.sum k < 2 ^ 16 := fun k h1 h4 => hfit k (by simp; omega)
  have hpos : ∀ k, 1 ≤ width pr.sum k := width_pos pr.sum
  have off (k : ℕ) (hk : k < 5) {a b : ℕ} (hb : b < 2 ^ 16) : ∀ m ∈ Icc a b, pt pts k ≠ nd m := fun m hm e =>
    hp ⟨k, hk⟩ ⟨m, by have := (mem_Icc.1 hm).2; omega, by rw [← e, pt, dif_pos hk]⟩
  have d1 : cs φ nd pr l₁ l₂ w st₁ msgs pts 1 ≠ inner φ nd pr u v w pts 1 := by
    have hi16 : Set.InjOn nd (Icc 1 16) := injOn_Icc hnd (by norm_num)
    rw [inner_one']
    refine takeAt_off nd 1 31 _ (injOn_Icc hnd (by norm_num)) (G₀_natDegree φ nd pr u v w hi16) (y₀ := x₀ + 1)
      (by simp; omega) (fun e => h0 ?_) (fun y hy ne => ?_) (off 0 (by norm_num) (by norm_num))
    · rw [G₀_gap φ nd pr u v l₁ l₂ w _ _ hi16 hx] at e
      exact (add_eq_left.1 e.symm)
    · simp only [mem_Icc] at hy
      by_cases h16 : y ≤ 16
      · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
        rw [G₀_gap φ nd pr u v l₁ l₂ w _ _ hi16 (by omega), h1 x (by omega) (by omega), add_zero]
        rfl
      · simp only [sumS₀, shares₀, if_neg h16]
        rw [← value_zero φ nd pr u v w st₁ pv pts]
        exact honest_at φ nd pr u v l₁ l₂ w st₁ pv pts 0 (by norm_num) (by simp [Sent]; omega)
  have step : ∀ k, k ≤ 2 → cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1) ≠ inner φ nd pr u v w pts (k + 1) →
      cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 2) ≠ inner φ nd pr u v w pts (k + 2) := by
    intro k hk ih
    have hL := hpos (k + 1)
    have hWk := hW (k + 1) (by omega) (by omega)
    have hiL : Set.InjOn nd (Icc 1 (width pr.sum (k + 1))) := injOn_Icc hnd (by omega)
    rw [inner_succ]
    set G := Gmid nd (width pr.sum (k + 1)) (blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)))
      (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1 with hG
    have hval : ∀ y, 1 ≤ y → y ≤ 2 * width pr.sum (k + 1) - 1 → y ≠ width pr.sum (k + 1) →
        sumS pr st₁ msgs (k + 1) y = G.eval (nd y) := fun y a b c => by
      rw [honest_at φ nd pr u v l₁ l₂ w st₁ pv pts (k + 1) (by omega)
        (by simp only [Sent, if_neg (show k + 1 ≠ 0 by omega), if_neg (show k + 1 ≠ 4 by omega)]; omega),
        value_mid φ nd pr u v w st₁ pv pts (by omega) (by omega)]
    refine takeAt_off nd 1 (2 * width pr.sum (k + 1) - 1) G (injOn_Icc hnd (by omega))
      ((Gmid_natDegree nd _ _ _ _ hiL).trans (by omega)) (y₀ := width pr.sum (k + 1)) (by simp; omega)
      (sharesL_off nd _ hL G _ (Gmid_sum_inner φ nd pr u v w pts k hiL) (fun m hm => ?_) ih) (fun y hy ne => ?_)
      (off (k + 1) (by omega) (by omega))
    · simp only [mem_Icc] at hm; exact hval m (by omega) (by omega) (by omega)
    · simp only [mem_Icc] at hy; exact (if_neg ne).trans (hval y hy.1 hy.2 ne)
  have d4 := step 2 (by norm_num) (step 1 (by norm_num) (step 0 (by norm_num) d1))
  have hL := hpos 4
  have hW4 := hW 4 (by norm_num) le_rfl
  have hiL : Set.InjOn nd (Icc 0 (width pr.sum 4)) := injOn_Icc hnd (by omega)
  unfold test
  rw [pair_fst_mul, pair_snd_sum, ← takeAt_eq]
  set G := G₄ nd (width pr.sum 4) (vU φ nd pr u w pts 4).1 (vV φ nd pr v pts 4).1 (st₁ (offset pr.sum 4)) pv with hG
  have hval : ∀ y, y ≤ 2 * width pr.sum 4 → y ≠ width pr.sum 4 → sumS pr st₁ msgs 4 y = G.eval (nd y) := fun y a b => by
    rw [honest_at φ nd pr u v l₁ l₂ w st₁ pv pts 4 (by norm_num) ⟨a, b⟩, value_four]
  refine (takeAt_off nd 0 (2 * width pr.sum 4) G (injOn_Icc hnd (by omega)) (G₄_natDegree nd _ _ _ _ _ hiL)
    (y₀ := width pr.sum 4) (by simp; omega)
    (sharesL_off nd _ hL G _ (G₄_sum_inner φ nd pr u v w pv pts hiL _) (fun m hm => ?_) d4) (fun y hy ne => ?_)
    (off 4 (by norm_num) (by omega))).symm
  · simp only [mem_Icc] at hm; exact hval m (by omega) (by omega)
  · simp only [mem_Icc] at hy; exact (if_neg ne).trans (hval y hy.2 ne)
end Nunatak.Engine.Check
