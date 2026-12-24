import Nunatak.Engine.Proof.Check.Levels
/-! # One level at a time

The claim that stands after each point, computed from the sums of the two verifiers' shares, and the polynomial that the
level's values should follow. At each level the claim after the point is the value there of the interpolant of the summed
shares, and the inner product of the folded vectors is the value there of the level's polynomial. Both sum, over the
nodes of the blocks, to the claim before the level and to the inner product before it. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial

section Steps
variable {E K : Type} [Field E] [CommRing K] (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K)
  (w st₁ : ℕ → E) (pv : E) (msgs : Fin 5 → ℕ → E) (pts : Fin 5 → E)

/-- `V₁`'s vector. -/
abbrev vU (k : ℕ) := vecAt φ nd pr (fun s => w (rel pr s)) u pts k
/-- `V₂`'s vector. -/
abbrev vV (k : ℕ) := vecAt φ nd pr (fun _ => 1) v pts k
/-- The sums of the verifiers' shares at level 0. -/
def sumS₀ : ℕ → E := fun y => shares₀ φ pr l₁ w (given₁ pr.sum st₁ 0) y + shares₀ φ pr l₂ w (given₂ pr.sum msgs 0) y
/-- The sums of the verifiers' shares at later levels. -/
def sumS : ℕ → ℕ → E := fun k y => given₁ pr.sum st₁ k y + given₂ pr.sum msgs k y
/-- The claim after `j` points. -/
def cs (j : ℕ) : E := sumClaim nd pr (sumS₀ φ pr l₁ l₂ w st₁ msgs) (sumS pr st₁ msgs) pts j
/-- The inner product of the vectors after `j` points. -/
def inner (j : ℕ) : E := ∑ e ∈ range (vU φ nd pr u w pts j).2, (vU φ nd pr u w pts j).1 e * (vV φ nd pr v pts j).1 e

theorem claims_sum (j : ℕ) :
    claimAt φ nd pr l₁ w (given₁ pr.sum st₁) pts j + claimAt φ nd pr l₂ w (given₂ pr.sum msgs) pts j =
      cs φ nd pr l₁ l₂ w st₁ msgs pts j :=
  claimAt_add φ nd pr l₁ l₂ w _ _ pts j

theorem doomed_mid (j : ℕ) (h0 : j ≠ 0) (h5 : j ≠ 5) :
    Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs pts j ↔ cs φ nd pr l₁ l₂ w st₁ msgs pts j ≠ inner φ nd pr u v w pts j := by
  rw [← claims_sum]
  unfold Doomed
  split
  · exact absurd rfl h0
  · exact absurd rfl h5
  · rfl

/-! ## Level 0 -/

theorem cs_one : cs φ nd pr l₁ l₂ w st₁ msgs pts 1 = (ip nd 1 31 (sumS₀ φ pr l₁ l₂ w st₁ msgs)).eval (pt pts 0) := by
  simp only [cs, sumClaim, takeAt_eq]

theorem inner_one' : inner φ nd pr u v w pts 1 = (G₀ φ nd pr u v w).eval (pt pts 0) := inner_one φ nd pr u v w pts

/-! ## Levels 1 to 3 -/

theorem cs_succ (k : ℕ) : cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 2) =
    (ip nd 1 (2 * width pr.sum (k + 1) - 1) (sharesL (width pr.sum (k + 1)) (cs φ nd pr l₁ l₂ w st₁ msgs pts (k + 1))
      (sumS pr st₁ msgs (k + 1)))).eval (pt pts (k + 1)) := by
  simp only [cs, sumClaim, takeAt_eq]

theorem inner_succ (k : ℕ) : inner φ nd pr u v w pts (k + 2) =
    (Gmid nd (width pr.sum (k + 1)) (blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)))
      (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1).eval (pt pts (k + 1)) := by
  unfold inner vU vV
  rw [vecAt_two, vecAt_two, len_indep φ nd pr (fun _ => 1) (fun s => w (rel pr s)) v u pts (k + 1)]
  exact Gmid_fold _ _ _ _ _ _

/-- The values of the level's polynomial at the nodes of the blocks sum to the inner product before the level. -/
theorem Gmid_sum_inner (k : ℕ) (h : Set.InjOn nd (Icc 1 (width pr.sum (k + 1)))) :
    ∑ m ∈ Icc 1 (width pr.sum (k + 1)), (Gmid nd (width pr.sum (k + 1))
      (blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)))
      (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1).eval (nd m) = inner φ nd pr u v w pts (k + 1) := by
  have h1 := Gmid_sum nd (width pr.sum (k + 1)) (blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)))
    (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1 h
  have h2 := inner_trunc (vU φ nd pr u w pts (k + 1)).1 (vV φ nd pr v pts (k + 1)).1
    (le_mul_blocks (vU φ nd pr u w pts (k + 1)).2 (width pr.sum (k + 1)) (width_pos _ _))
    (vecAt_zero φ nd pr (fun s => w (rel pr s)) u pts (k + 1))
  rw [h1, h2]; rfl

/-- The interpolant of a later level's shares takes values at the nodes 1 to `L` that sum to the claim. -/
theorem H_sum (L a c : ℕ) (hL : 1 ≤ L) (ha : a ≤ 1) (hc : L ≤ c) (h : Set.InjOn nd (Icc a c)) (cl : E) (S : ℕ → E) :
    ∑ m ∈ Icc 1 L, (ip nd a c (sharesL L cl S)).eval (nd m) = cl := by
  refine (sum_congr rfl fun m hm => ?_).trans (sum_sharesL L hL cl S)
  simp only [mem_Icc] at hm
  have hm' : m ∈ Icc a c := by simp only [mem_Icc]; omega
  exact Lagrange.eval_interpolate_at_node (sharesL L cl S) h hm'

/-! ## Level 4 and the final test -/

theorem pair_fst_mul : (pair₁ φ nd pr u l₁ w st₁ pts).1 * (pair₂ φ nd pr v l₂ w msgs pv pts).1 =
    (G₄ nd (width pr.sum 4) (vU φ nd pr u w pts 4).1 (vV φ nd pr v pts 4).1 (st₁ (offset pr.sum 4)) pv).eval (pts 4) := by
  simp only [pair₁, pair₂, pairOf, G₄, eval_mul, takeAt_eq, ip]

theorem pair_snd_sum : (pair₁ φ nd pr u l₁ w st₁ pts).2 + (pair₂ φ nd pr v l₂ w msgs pv pts).2 =
    (ip nd 0 (2 * width pr.sum 4) (sharesL (width pr.sum 4) (cs φ nd pr l₁ l₂ w st₁ msgs pts 4)
      (sumS pr st₁ msgs 4))).eval (pts 4) := by
  rw [pair₁, pair₂, pair_snd_add, takeAt_eq]
  rfl

theorem G₄_sum_inner (h : Set.InjOn nd (Icc 0 (width pr.sum 4))) (pu : E) :
    ∑ m ∈ Icc 1 (width pr.sum 4), (G₄ nd (width pr.sum 4) (vU φ nd pr u w pts 4).1 (vV φ nd pr v pts 4).1 pu pv).eval
      (nd m) = inner φ nd pr u v w pts 4 := by
  rw [G₄_sum _ _ _ _ _ _ h, inner]
  exact inner_trunc _ _ (len_le_width φ nd pr _ u pts) (vecAt_zero φ nd pr _ u pts 4)

theorem doomed_five : Doomed φ nd pr u v l₁ l₂ w st₁ pv msgs pts 5 ↔
    (ip nd 0 (2 * width pr.sum 4) (sharesL (width pr.sum 4) (cs φ nd pr l₁ l₂ w st₁ msgs pts 4)
      (sumS pr st₁ msgs 4))).eval (pts 4) ≠
    (G₄ nd (width pr.sum 4) (vU φ nd pr u w pts 4).1 (vV φ nd pr v pts 4).1 (st₁ (offset pr.sum 4)) pv).eval (pts 4) := by
  simp only [Doomed, test]
  rw [pair_fst_mul, pair_snd_sum]
  exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

/-! ## Matching a polynomial -/

/-- If the summed shares at the sent nodes follow a polynomial whose values at the nodes 1 to `L` sum to the claim, then
all the shares of the level follow it. -/
theorem sharesL_match (L : ℕ) (hL : 1 ≤ L) (G : E[X]) (cl : E) (S : ℕ → E) (hcl : ∑ m ∈ Icc 1 L, G.eval (nd m) = cl)
    (hS : ∀ m ∈ Icc 1 (L - 1), S m = G.eval (nd m)) {y : ℕ} (hy : y ≠ L → S y = G.eval (nd y)) :
    sharesL L cl S y = G.eval (nd y) := by
  unfold sharesL
  split_ifs with h
  · subst h
    obtain ⟨L', rfl⟩ : ∃ L', y = L' + 1 := ⟨y - 1, by omega⟩
    rw [← hcl, sum_Icc_succ_top (by omega), show L' + 1 - 1 = L' by omega, sum_congr rfl fun m hm => hS m (by
      simpa using hm)]
    ring
  · exact hy h

end Steps
end Nunatak.Engine.Check
