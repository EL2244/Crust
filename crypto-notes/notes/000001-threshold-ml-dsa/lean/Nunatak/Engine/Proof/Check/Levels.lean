import Nunatak.Engine.Proof.Check.Basics
/-! # The polynomials of the levels

The prover's values at a level are those of one polynomial: `G₀ = ∑_s wt_{j(s)} u_s v_s` at level 0, `∑_e U_e V_e` over
the entries of the blocks at levels 1 to 3, and the product of the two polynomials through `pu, U` and `pv, V` at level 4.
Each has at most the degree that `deg` gives, its values at the nodes of the blocks sum to the inner product of the vectors,
and at the point that closes the level it equals the inner product of the folded vectors. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Polynomial

section Levels
variable {E K : Type} [Field E] [CommRing K]

/-- The interpolant through the nodes `a` to `b`. -/
abbrev ip (nd : ℕ → E) (a b : ℕ) (g : ℕ → E) : E[X] := Lagrange.interpolate (Icc a b) nd g

theorem injOn_Icc {nd : ℕ → E} (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) {a b : ℕ} (hb : b < 2 ^ 16) :
    Set.InjOn nd (Icc a b) :=
  hnd.mono fun y hy => by simp only [coe_Icc, Set.mem_Icc] at hy; exact Set.mem_Iio.2 (by omega)

theorem sum_Icc_one {M : Type} [AddCommMonoid M] : ∀ (L : ℕ) (f : ℕ → M), ∑ m ∈ Icc 1 L, f m = ∑ i ∈ range L, f (i + 1)
  | 0, f => by simp
  | L + 1, f => by rw [sum_Icc_succ_top (by omega), sum_range_succ, sum_Icc_one L f]

theorem sum_blocks {M : Type} [AddCommMonoid M] (b : ℕ) (F : ℕ → M) :
    ∀ L, ∑ i ∈ range L, ∑ e ∈ range b, F (i * b + e) = ∑ t ∈ range (L * b), F t
  | 0 => by simp
  | L + 1 => by rw [sum_range_succ, sum_blocks b F L, show (L + 1) * b = L * b + b by ring, sum_range_add]

/-- A sum of products over `N` places is the one over `n` places when the first vector is zero from `n` on. -/
theorem inner_trunc (U V : ℕ → E) {n N : ℕ} (hnN : n ≤ N) (hU : ∀ e, n ≤ e → U e = 0) :
    ∑ t ∈ range N, U t * V t = ∑ t ∈ range n, U t * V t := by
  rw [show N = n + (N - n) by omega, sum_range_add]
  simp [hU]

/-- The shares of a later level at the nodes 1 to `L` sum to the claim. -/
theorem sum_sharesL (L : ℕ) (hL : 1 ≤ L) (cl : E) (S : ℕ → E) : ∑ m ∈ Icc 1 L, sharesL L cl S m = cl := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [sum_Icc_succ_top (by omega)]
  unfold sharesL
  rw [if_pos rfl, show L' + 1 - 1 = L' by omega]
  rw [sum_congr rfl fun m hm => if_neg (show m ≠ L' + 1 by simp at hm; omega)]
  ring

/-! ## Level 0 -/

/-- The polynomial of level 0. -/
def G₀ (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w : ℕ → E) : E[X] :=
  ∑ s ∈ range pr.sum, C (w (rel pr s)) * (ip nd 1 16 (lanes φ pr.sum u s) * ip nd 1 16 (lanes φ pr.sum v s))

theorem value_zero (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E)
    (y : E) : value φ nd pr u v w st₁ pv pts 0 y = (G₀ φ nd pr u v w).eval y := by
  simp only [value, if_pos rfl, G₀, eval_finsetSum, eval_mul, eval_C, takeAt_eq, ip]
  exact sum_congr rfl fun s _ => by ring

theorem G₀_natDegree (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w : ℕ → E)
    (h : Set.InjOn nd (Icc 1 16)) : (G₀ φ nd pr u v w).natDegree ≤ 30 := by
  unfold G₀
  refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  have h1 : (ip nd 1 16 (lanes φ pr.sum u s)).natDegree ≤ 16 - 1 := interp_natDegree_le nd 1 16 _ h
  have h2 : (ip nd 1 16 (lanes φ pr.sum v s)).natDegree ≤ 16 - 1 := interp_natDegree_le nd 1 16 _ h
  omega

/-- At the node of lane `x`, `G₀` is the weighted sum of the lane's products. -/
theorem G₀_node (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w : ℕ → E) (h : Set.InjOn nd (Icc 1 16))
    {x : ℕ} (hx : x < 16) : (G₀ φ nd pr u v w).eval (nd (x + 1)) =
      ∑ j ∈ range pr.length, w j * φ (∑ t ∈ range (pr.getD j 0),
        u (x * pr.sum + slot pr j t) * v (x * pr.sum + slot pr j t)) := by
  have hm : x + 1 ∈ Icc 1 16 := by simp; omega
  have hs := sum_slots pr (fun j s => w j * (φ (u (x * pr.sum + s)) * φ (v (x * pr.sum + s))))
  simp only [G₀, eval_finsetSum, eval_mul, eval_C, Lagrange.eval_interpolate_at_node _ h hm, lanes,
    show x + 1 - 1 = x by omega]
  rw [hs]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum, mul_sum]
  exact sum_congr rfl fun t _ => by rw [map_mul]

/-- At the node of lane `x`, `G₀` is the sum of the verifiers' shares plus the lane's gap. -/
theorem G₀_gap (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w : ℕ → E) (g₁ g₂ : ℕ → E)
    (h : Set.InjOn nd (Icc 1 16)) {x : ℕ} (hx : x < 16) :
    (G₀ φ nd pr u v w).eval (nd (x + 1)) =
      shares₀ φ pr l₁ w g₁ (x + 1) + shares₀ φ pr l₂ w g₂ (x + 1) + gap φ pr u v l₁ l₂ w x := by
  rw [G₀_node φ nd pr u v w h hx]
  simp only [shares₀, if_pos (show x + 1 ≤ 16 by omega), show x + 1 - 1 = x by omega, gap, map_add, mul_add,
    sum_add_distrib]
  ring

/-- The inner product of the vectors folded after level 0 is `G₀` at the point. -/
theorem inner_one (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w : ℕ → E) (pts : Fin 5 → E) :
    ∑ e ∈ range (vecAt φ nd pr (fun s => w (rel pr s)) u pts 1).2,
      (vecAt φ nd pr (fun s => w (rel pr s)) u pts 1).1 e * (vecAt φ nd pr (fun _ => 1) v pts 1).1 e =
    (G₀ φ nd pr u v w).eval (pt pts 0) := by
  simp only [vecAt, G₀, eval_finsetSum, eval_mul, eval_C]
  refine sum_congr rfl fun s hs => ?_
  simp only [fold₁, if_pos (mem_range.1 hs), takeAt_eq]
  ring

/-! ## Levels 1 to 3 -/

/-- The polynomial of a level with `L` blocks of length `b`. -/
def Gmid (nd : ℕ → E) (L b : ℕ) (U V : ℕ → E) : E[X] := ∑ e ∈ range b, ip nd 1 L (block U b e) * ip nd 1 L (block V b e)

theorem Gmid_natDegree (nd : ℕ → E) (L b : ℕ) (U V : ℕ → E) (h : Set.InjOn nd (Icc 1 L)) :
    (Gmid nd L b U V).natDegree ≤ 2 * L - 2 := by
  unfold Gmid
  refine natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_mul_le).trans ?_
  have h1 : (ip nd 1 L (block U b e)).natDegree ≤ L - 1 := interp_natDegree_le nd 1 L _ h
  have h2 : (ip nd 1 L (block V b e)).natDegree ≤ L - 1 := interp_natDegree_le nd 1 L _ h
  omega

/-- The values of the polynomial at the nodes 1 to `L` sum to the inner product of the vectors. -/
theorem Gmid_sum (nd : ℕ → E) (L b : ℕ) (U V : ℕ → E) (h : Set.InjOn nd (Icc 1 L)) :
    ∑ m ∈ Icc 1 L, (Gmid nd L b U V).eval (nd m) = ∑ t ∈ range (L * b), U t * V t := by
  rw [← sum_blocks b (fun t => U t * V t) L, sum_Icc_one]
  refine sum_congr rfl fun i hi => ?_
  have hm : i + 1 ∈ Icc 1 L := by simp at hi ⊢; omega
  simp only [Gmid, eval_finsetSum, eval_mul, Lagrange.eval_interpolate_at_node _ h hm, block, show i + 1 - 1 = i by omega]

/-- The inner product of the folded vectors is the polynomial at the point. -/
theorem Gmid_fold (nd : ℕ → E) (L b : ℕ) (U V : ℕ → E) (z : E) :
    ∑ e ∈ range b, fold nd L b U z e * fold nd L b V z e = (Gmid nd L b U V).eval z := by
  simp only [Gmid, eval_finsetSum, eval_mul]
  refine sum_congr rfl fun e he => ?_
  simp only [fold, if_pos (mem_range.1 he), takeAt_eq]

/-! ## Level 4 -/

/-- The polynomial of level 4: the product of the polynomials through `pu, U` and `pv, V`. -/
def G₄ (nd : ℕ → E) (L : ℕ) (U V : ℕ → E) (pu pv : E) : E[X] := ip nd 0 L (ext pu U) * ip nd 0 L (ext pv V)

theorem G₄_natDegree (nd : ℕ → E) (L : ℕ) (U V : ℕ → E) (pu pv : E) (h : Set.InjOn nd (Icc 0 L)) :
    (G₄ nd L U V pu pv).natDegree ≤ 2 * L := by
  unfold G₄
  refine (natDegree_mul_le).trans ?_
  have h1 : (ip nd 0 L (ext pu U)).natDegree ≤ L - 0 := interp_natDegree_le nd 0 L _ h
  have h2 : (ip nd 0 L (ext pv V)).natDegree ≤ L - 0 := interp_natDegree_le nd 0 L _ h
  omega

theorem G₄_sum (nd : ℕ → E) (L : ℕ) (U V : ℕ → E) (pu pv : E) (h : Set.InjOn nd (Icc 0 L)) :
    ∑ m ∈ Icc 1 L, (G₄ nd L U V pu pv).eval (nd m) = ∑ t ∈ range L, U t * V t := by
  rw [sum_Icc_one]
  refine sum_congr rfl fun i hi => ?_
  have hm : i + 1 ∈ Icc 0 L := by simp at hi ⊢; omega
  simp only [G₄, eval_mul, Lagrange.eval_interpolate_at_node _ h hm, ext, if_neg (Nat.succ_ne_zero i),
    show i + 1 - 1 = i by omega]

/-! ## The values of the honest prover -/

theorem len_indep (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c c' : ℕ → E) (tab tab' : ℕ → K) (pts : Fin 5 → E) :
    ∀ k, (vecAt φ nd pr c tab pts k).2 = (vecAt φ nd pr c' tab' pts k).2
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by rw [vecAt_two, vecAt_two]; dsimp only; rw [len_indep φ nd pr c c' tab tab' pts (k + 1)]

theorem value_mid (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E)
    {k : ℕ} (hk0 : k ≠ 0) (hk4 : k ≠ 4) (y : E) :
    value φ nd pr u v w st₁ pv pts k y = (Gmid nd (width pr.sum k)
      (blocks (vecAt φ nd pr (fun s => w (rel pr s)) u pts k).2 (width pr.sum k))
      (vecAt φ nd pr (fun s => w (rel pr s)) u pts k).1 (vecAt φ nd pr (fun _ => 1) v pts k).1).eval y := by
  simp only [value, if_neg hk0, if_neg hk4, Gmid, eval_finsetSum, eval_mul, takeAt_eq, ip]

theorem value_four (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w st₁ : ℕ → E) (pv : E) (pts : Fin 5 → E)
    (y : E) : value φ nd pr u v w st₁ pv pts 4 y = (G₄ nd (width pr.sum 4)
      (vecAt φ nd pr (fun s => w (rel pr s)) u pts 4).1 (vecAt φ nd pr (fun _ => 1) v pts 4).1
      (st₁ (offset pr.sum 4)) pv).eval y := by
  simp only [value, if_neg (show (4 : ℕ) ≠ 0 by norm_num), if_pos rfl, G₄, eval_mul, takeAt_eq, ip, if_true]

/-- The summed shares at a sent node are the value of the level's polynomial there, for the honest prover. -/
theorem honest_sum (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w st₁ : ℕ → E) (pv : E)
    (pts : Fin 5 → E) (i : Fin 5) {y : ℕ} (hy : Sent pr.sum i y) :
    given₁ pr.sum st₁ i y + given₂ pr.sum (level φ nd pr u v l₁ l₂ w st₁ pv pts) i y =
      value φ nd pr u v w st₁ pv pts i (nd y) := by
  obtain ⟨h1, h2⟩ := posOf_sent _ _ _ hy
  simp only [given₂, dif_pos i.isLt, Fin.eta, level, if_pos h1, h2, given₁]
  ring

end Levels
end Nunatak.Engine.Check
