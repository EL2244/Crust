import NistP.Formulas.LowerBound.Seven
import NistP.Formulas.LowerBound.Sums

/-!
# Six reductions are the least for a doubling from `(X, N, L, Z)`

With lazy reduction several products are added before they are reduced modulo the prime, so the
number of reductions can be smaller than the number of products. The model of this file counts
reductions only: a step forms a *sum of any number of products* of known values, with arbitrary
constant coefficients, and the result is known afterwards. Linear combinations of known values
are free, as in `NistP.Formulas.LowerBound.Programs`.

For the targets `X', N', L', N Z` of `NistP.Formulas.LowerBound.Seven` (free variables
`X, N, L, Z`, any polynomial scale, no division) six steps are necessary, and six are enough:

  `g = N²`, `D = L² - 3 g X`, `X' = L² - 2 g X`, `N' = 2 L D + g²`, `L' = D² + L N'`, `N Z`.

**The proof.** Each step adds one dimension to the known space. Two steps give a quadratic form
`q` and a polynomial whose parts of degree three and four are `q s` and `κ q²`. Of the combinations
of `X', N', L'` only `X'` has this shape, and then `q` is `N²` or `N X`. A third step gives a
quadratic polynomial in `X, N, L, q, X'`, and no combination of `N'` and `L'` is one. The target
`N Z` costs a step of its own: a substitution of a constant for `Z` makes it free.

**What is not covered.** As for the number of products: a fixed `a` or curve (six again in
`NistP.Formulas.LowerBound.FixedCurve`), other or longer states, several doublings computed together
(`NistP.Formulas.LowerBound.GrowthDoublings`), division. The model also lets no unreduced value be a
factor, and all four results count as reduced: values handed on unreduced to the next doubling are
outside it.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

theorem substZ_inputs (t : K) : ∀ f ∈ inputs K (Fin 4), substZ (C t) f ∈ inputs K (Fin 3) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨i, rfl⟩
    · simpa using one_mem_inputs
    · fin_cases i
      · simpa [substZ] using X_mem_inputs 0
      · simpa [substZ] using X_mem_inputs 1
      · simpa [substZ] using X_mem_inputs 2
      · simpa [substZ] using C_mem_inputs t
  | zero => simp
  | add f g _ _ hf hg => simpa using Submodule.add_mem _ hf hg
  | smul a f _ hf => simpa using Submodule.smul_mem _ a hf

theorem totalDegree_inputs {σ : Type*} : ∀ f ∈ inputs K σ, f.totalDegree ≤ 1 := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem f hf => rcases hf with rfl | ⟨i, rfl⟩ <;> simp
  | zero => simp
  | add f g _ _ hf hg => exact (totalDegree_add f g).trans (max_le hf hg)
  | smul a f _ hf => exact (totalDegree_smul_le a f).trans hf

theorem ReachSum.totalDegree_le {k : ℕ} {W : Submodule K (B K)}
    (h : ReachSum (inputs K (Fin 4)) k W) : ∀ f ∈ W, f.totalDegree ≤ 2 ^ k := fun f hf => by
  have := h.bound (fun f => f.totalDegree) (fun f g => totalDegree_add f g)
    (fun c f => totalDegree_smul_le c f) (fun f g => totalDegree_mul f g) totalDegree_inputs f hf
  rwa [mul_one] at this

theorem ReachSum.subst {k : ℕ} {W : Submodule K (B K)} (h : ReachSum (inputs K (Fin 4)) k W)
    (t : K) : ∃ V, ReachSum (inputs K (Fin 3)) k V ∧ ∀ f ∈ W, substZ (C t) f ∈ V :=
  h.map (substZ (C t)).toRingHom id (fun c y => by simp) (substZ_inputs t)

theorem ReachSum.subst_save {k : ℕ} {W : Submodule K (B K)} (h : ReachSum (inputs K (Fin 4)) k W)
    (t : K) {y : B K} (hy : y ∈ W) (hd : 2 ≤ y.totalDegree)
    (hf : substZ (C t) y ∈ inputs K (Fin 3)) :
    ∃ j V, k = j + 1 ∧ ReachSum (inputs K (Fin 3)) j V ∧ ∀ f ∈ W, substZ (C t) f ∈ V :=
  h.map_save (substZ (C t)).toRingHom id (fun c y => by simp) (substZ_inputs t) hy
    (fun h₀ => absurd (totalDegree_inputs y h₀) (by omega)) hf

theorem natDegree_substZ_le (t : K) (f : B K) :
    (gr (substZ (C t) f)).natDegree ≤ f.totalDegree := by
  have one : ∀ i, (gr (substZ (C t) (X i))).natDegree ≤ 1 := fun i =>
    natDegree_inputs _ (substZ_inputs t _ (X_mem_inputs i))
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, ← smul_eq_C_mul, map_smul, gr_smul, Finsupp.prod, map_prod, map_prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow, map_pow]
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d i) (one i))

theorem z_dvd_sub (u : B K) : z ∣ u - incl (substZ 0 u) := by
  induction u using MvPolynomial.induction_on with
  | C a => simp [substZ, incl]
  | add f g hf hg =>
    convert dvd_add hf hg using 1
    simp only [map_add]; ring
  | mul_X f i hf =>
    have hi : z ∣ X i - incl (substZ (0 : A K) (X i)) := by fin_cases i <;> simp [substZ, incl]
    convert dvd_add (hf.mul_right (X i)) (hi.mul_left (incl (substZ 0 f))) using 1
    simp only [map_mul]; ring

theorem exists_substZ_C_ne_zero [Infinite K] {u : B K} (hu : u ≠ 0) :
    ∃ t : K, substZ (C t) u ≠ 0 := by
  simpa using exists_substZ_ne_zero hu 0 one_ne_zero

theorem totalDegree_mul_nz {u : B K} (hu : u ≠ 0) :
    (u * n * z).totalDegree = u.totalDegree + 2 := by
  rw [totalDegree_mul_of_isDomain (mul_ne_zero hu (X_ne_zero _)) (X_ne_zero _),
    totalDegree_mul_of_isDomain hu (X_ne_zero _), totalDegree_X, totalDegree_X]

theorem natDegree_substZ_mul_nz (t s : K) (u : B K) :
    (gr (substZ (C t) (s • (u * n * z)))).natDegree ≤ (gr (substZ (C t) u)).natDegree + 1 := by
  have e : substZ (C t) (s • (u * n * z)) = (s * t) • (substZ (C t) u * X 1) := by
    rw [map_smul]
    simp only [map_mul, substZ_z, substZ_n, smul_eq_C_mul]; ring
  rw [e, gr_smul, map_mul gr]
  have h₁ := natDegree_inputs _ (X_mem_inputs (K := K) (1 : Fin 3))
  have h₂ := Polynomial.natDegree_mul_le (p := gr (substZ (C t) u)) (q := gr (X 1))
  exact (Polynomial.natDegree_C_mul_le _ _).trans (h₂.trans (Nat.add_le_add_left h₁ _))

/-- If `u N Z²` is known after two steps, then at `Z = t` three steps reach degree four only. -/
theorem third_step_low {u : B K} (hu : u ≠ 0) (t : K) {V₂ V₃ : Submodule K (B K)}
    (h₂ : ReachSum (inputs K (Fin 4)) 2 V₂) (h₃ : ReachSum V₂ 1 V₃) (hm : z * u * n * z ∈ V₂) :
    ∀ f ∈ V₃, (gr (substZ (C t) f)).natDegree ≤ 4 := by
  have dz := totalDegree_mul_nz (mul_ne_zero (X_ne_zero 3) hu)
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hu, totalDegree_X] at dz
  have d₄ := h₂.totalDegree_le _ hm
  obtain ⟨V₁, w, h₁, -, rfl⟩ := h₂.succ_inv
  have le₂ := step_le hm fun h => by
    have := h₁.totalDegree_le _ h
    omega
  refine h₃.bound (fun f => (gr (substZ (C t) f)).natDegree)
    (fun f g => by rw [map_add, map_add]; exact Polynomial.natDegree_add_le _ _)
    (fun c f => by rw [map_smul, gr_smul]; exact Polynomial.natDegree_C_mul_le _ _)
    (fun f g => by rw [map_mul, map_mul]; exact Polynomial.natDegree_mul_le) (d := 2)
    fun f hf => ?_
  obtain ⟨s, v, hv, rfl⟩ := mem_step.1 (le₂ hf)
  have d₁ := (natDegree_substZ_le t _).trans (h₁.totalDegree_le _ hv)
  have d₂ := natDegree_substZ_le t u
  have d₃ := natDegree_substZ_mul_nz t (s * t) u
  have e : substZ (C t) (s • (z * u * n * z)) = substZ (C t) ((s * t) • (u * n * z)) := by
    rw [map_smul, map_smul]
    simp only [map_mul, substZ_z, smul_eq_C_mul]; ring
  rw [map_add, map_add, e]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))

/-- The case of a scale `u Z` that is not constant at `Z = t`: `u N Z²` is the second step. -/
theorem step_for_Z_aux {u : B K} (hu : u ≠ 0) {m : ℕ} (g : Fin (m + 1) → B K) (t : K)
    (hd : 1 ≤ (gr (substZ (C t) (z * u))).natDegree)
    (H : ∀ c : Fin (m + 1) → K, (gr (substZ (C t) (∑ i, c i • g i))).natDegree
      < 3 + 2 * (gr (substZ (C t) (z * u))).natDegree → c = 0)
    {W : Submodule K (B K)} (h : ReachSum (inputs K (Fin 4)) (2 + (1 + m)) W) (hg : ∀ i, g i ∈ W)
    (hz : z * u * n * z ∈ W) : False := by
  obtain ⟨V₂, h₂, h'⟩ := h.split
  obtain ⟨V₃, h₃, h''⟩ := h'.split
  obtain ⟨c, hc, hm⟩ := h'.exists_relation (m := m + 2) (by omega) (Fin.cons (z * u * n * z) g)
    (Fin.cases hz hg)
  rw [Fin.sum_univ_succ] at hm
  simp only [Fin.cons_zero, Fin.cons_succ] at hm
  have hc' := H (fun i => c i.succ) (by
    have d₁ := (natDegree_substZ_le t _).trans (h₂.totalDegree_le _ hm)
    have d₂ := natDegree_substZ_mul_nz t (c 0) (z * u)
    rw [← add_sub_cancel_left (c 0 • (z * u * n * z)) (∑ i, c (Fin.succ i) • g i), map_sub,
      map_sub]
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by omega)))
  have hc'' : ∀ i : Fin (m + 1), c i.succ = 0 := congrFun hc'
  have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun i => Fin.cases h0 hc'' i)
  simp only [hc'', zero_smul, Finset.sum_const_zero, add_zero, Submodule.smul_mem_iff _ hc0] at hm
  obtain ⟨d, hd0, hm'⟩ := h''.exists_relation (m := m + 1) (by omega) g hg
  have := third_step_low hu t h₂ h₃ hm _ hm'
  exact hd0 (H d (by omega))

/-- The target `u N Z` costs a step of its own, beside `m + 1` targets `g` that need `m + 3` steps
when `Z` is a constant and that have no combination of low degree when the scale is not constant. -/
theorem step_for_Z [Infinite K] {u : B K} (hu : u ≠ 0) {m : ℕ} (g : Fin (m + 1) → B K)
    (H₁ : ∀ t : K, substZ (C t) u ≠ 0 → ∀ j V, ReachSum (inputs K (Fin 3)) j V →
      (∀ i, substZ (C t) (g i) ∈ V) → m + 3 ≤ j)
    (H₂ : ∀ t : K, 1 ≤ (gr (substZ (C t) u)).natDegree → ∀ c : Fin (m + 1) → K,
      (gr (substZ (C t) (∑ i, c i • g i))).natDegree < 3 + 2 * (gr (substZ (C t) u)).natDegree →
      c = 0)
    {k : ℕ} {W : Submodule K (B K)} (h : ReachSum (inputs K (Fin 4)) k W) (hg : ∀ i, g i ∈ W)
    (hz : u * n * z ∈ W) : m + 4 ≤ k := by
  -- if a constant for `Z` makes `u N Z` free, one step is saved
  have save : ∀ t : K, substZ (C t) u ≠ 0 → substZ (C t) (u * n * z) ∈ inputs K (Fin 3) →
      m + 4 ≤ k := fun t ht hf => by
    obtain ⟨j, V, rfl, hV, hm⟩ := h.subst_save t hz (by rw [totalDegree_mul_nz hu]; omega) hf
    exact Nat.succ_le_succ (H₁ t ht j V hV fun i => hm _ (hg i))
  by_cases h0 : substZ (C 0) u = 0
  swap
  · refine save 0 h0 ?_
    rw [map_mul, substZ_z, C_0, mul_zero]
    exact Submodule.zero_mem _
  obtain ⟨u', rfl⟩ : z ∣ u := by
    have := z_dvd_sub u
    rw [C_0] at h0
    rwa [h0, map_zero, sub_zero] at this
  obtain ⟨t, ht⟩ := exists_substZ_C_ne_zero hu
  rcases Nat.eq_zero_or_pos (gr (substZ (C t) (z * u'))).natDegree with hd | hd
  · obtain ⟨c, hc⟩ := eq_C_of_natDegree hd
    refine save t ht ?_
    rw [map_mul, map_mul, hc, substZ_n, substZ_z, mul_comm, ← smul_eq_C_mul, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (X_mem_inputs _))
  by_contra hk
  obtain ⟨W', hW', le⟩ := h.pad (j := 2 + (1 + m)) (by omega)
  exact step_for_Z_aux (right_ne_zero_of_mul hu) g t hd (H₂ t hd) hW' (fun i => le (hg i)) (le hz)

/-- The numbers of reductions with which all of `S` can be computed from `X, N, L, Z`. -/
def EnoughSteps (S : List (B K)) : Set ℕ :=
  {k | ∃ W, ReachSum (inputs K (Fin 4)) k W ∧ ∀ f ∈ S, f ∈ W}

/-- As many reductions as multiplications are enough. -/
theorem enough_subset (S : List (B K)) : Enough S ⊆ EnoughSteps S :=
  fun _ ⟨W, hW, hm⟩ => ⟨W, hW.reachSum, hm⟩

/-- All four bounds at once. -/
theorem step_bounds (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : B K} (hu : u ≠ 0) {k : ℕ}
    {W : Submodule K (B K)} (h : ReachSum (inputs K (Fin 4)) k W) (hX : u ^ 2 * dblX x n l ∈ W)
    (hN : u ^ 3 * dblN x n l ∈ W) :
    4 ≤ k ∧ (u * n * z ∈ W → 5 ≤ k) ∧
      (u ^ 4 * dblL x n l ∈ W → 5 ≤ k ∧ (u * n * z ∈ W → 6 ≤ k)) := by
  -- a program over `K` is one over its algebraic closure, which is infinite
  let σ := algebraMap K (AlgebraicClosure K)
  have hσ : Function.Injective σ := σ.injective
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := fun h => h2 (hσ (by simpa [map_ofNat] using h))
  have h3' : (3 : AlgebraicClosure K) ≠ 0 := fun h => h3 (hσ (by simpa [map_ofNat] using h))
  obtain ⟨W', hW', hm⟩ := h.map (MvPolynomial.map σ) σ (W₀ := inputs _ (Fin 4))
    (fun c f => by simp [smul_eq_C_mul]) fun f hf => by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        rcases hf with rfl | ⟨i, rfl⟩
        · simpa using one_mem_inputs
        · simpa using X_mem_inputs i
      | zero => simp
      | add f g _ _ hf hg => simpa using Submodule.add_mem _ hf hg
      | smul a f _ hf => simpa [smul_eq_C_mul] using Submodule.smul_mem _ (σ a) hf
  have hu' : MvPolynomial.map σ u ≠ 0 := fun h0 => hu (map_injective σ hσ (by simpa using h0))
  have mX : MvPolynomial.map σ u ^ 2 * dblX x n l ∈ W' := by
    simpa [dblX, map_ofNat] using hm _ hX
  have mN : MvPolynomial.map σ u ^ 3 * dblN x n l ∈ W' := by
    simpa [dblN, map_ofNat] using hm _ hN
  have mL : u ^ 4 * dblL x n l ∈ W → MvPolynomial.map σ u ^ 4 * dblL x n l ∈ W' := fun h => by
    simpa [dblL, dblN, map_ofNat] using hm _ h
  have mZ : u * n * z ∈ W → MvPolynomial.map σ u * n * z ∈ W' := fun h => by simpa using hm _ h
  generalize MvPolynomial.map σ u = v at hu' mX mN mL mZ
  obtain ⟨t, ht⟩ := exists_substZ_C_ne_zero hu'
  obtain ⟨V, hV, hm'⟩ := hW'.subst t
  have e := fun t => substZ_targets (C t) v
  refine ⟨four_steps_le h2' h3' ht hV ((e t).1 ▸ hm' _ mX) ((e t).2.1 ▸ hm' _ mN), fun hZ => ?_,
    fun hL => ⟨five_steps_le h2' h3' ht hV ((e t).1 ▸ hm' _ mX) ((e t).2.1 ▸ hm' _ mN)
      ((e t).2.2 ▸ hm' _ (mL hL)), fun hZ => ?_⟩⟩
  · refine step_for_Z hu' ![v ^ 2 * dblX x n l, v ^ 3 * dblN x n l]
      (fun t ht j V hV hm => four_steps_le h2' h3' ht hV ((e t).1 ▸ hm 0) ((e t).2.1 ▸ hm 1))
      (fun t hd c hc => ?_) hW' (fun i => by fin_cases i <;> simp [mX, mN]) (mZ hZ)
    have := natDegree_comb h2' h3' hd (γ := c 0) (α := c 1) (β := 0)
      (lt_of_eq_of_lt (congrArg (fun p => (gr p).natDegree) (by
        rw [comb, ← (e t).1, ← (e t).2.1]; simp [Fin.sum_univ_succ])) hc)
    ext i; fin_cases i <;> simp [this.1, this.2.1]
  · refine step_for_Z hu' ![v ^ 2 * dblX x n l, v ^ 3 * dblN x n l, v ^ 4 * dblL x n l]
      (fun t ht j V hV hm => five_steps_le h2' h3' ht hV ((e t).1 ▸ hm 0) ((e t).2.1 ▸ hm 1)
        ((e t).2.2 ▸ hm 2))
      (fun t hd c hc => ?_) hW' (fun i => by fin_cases i <;> simp [mX, mN, mL hL]) (mZ hZ)
    have := natDegree_comb h2' h3' hd (γ := c 0) (α := c 1) (β := c 2)
      (lt_of_eq_of_lt (congrArg (fun p => (gr p).natDegree) (by
        rw [comb, ← (e t).1, ← (e t).2.1, ← (e t).2.2]; simp [Fin.sum_univ_succ, add_assoc])) hc)
    ext i; fin_cases i <;> simp [this.1, this.2.1, this.2.2]

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : B K} (hu : u ≠ 0) {k : ℕ}
include h2 h3 hu

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program that computes
`u² X', u³ N', u⁴ L', u N Z` from free `X, N, L, Z`, for any polynomial `u ≠ 0`, needs at least six
reductions, however many products are added up before each of them. -/
theorem six_reductions_le (h : k ∈ EnoughSteps [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l,
    u ^ 4 * dblL x n l, u * n * z]) : 6 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  exact ((step_bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))).2.2 (hm _ (by simp))).2
    (hm _ (by simp))

/-- STATUS: Without `Z'` at least five reductions, at any polynomial scale. -/
theorem five_reductions_le_without_Z
    (h : k ∈ EnoughSteps [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u ^ 4 * dblL x n l]) :
    5 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  exact ((step_bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))).2.2 (hm _ (by simp))).1

/-- STATUS: Without `L'` at least five reductions, at any polynomial scale. -/
theorem five_reductions_le_without_L
    (h : k ∈ EnoughSteps [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u * n * z]) : 5 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  exact (step_bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))).2.1 (hm _ (by simp))

/-- STATUS: For `X'` and `N'` alone at least four reductions, at any polynomial scale. -/
theorem four_reductions_le_without_L_Z
    (h : k ∈ EnoughSteps [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l]) : 4 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  exact (step_bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))).1

end

/-- STATUS: Any four polynomials `X'', N'', L'', Z''` with `Z'' ≠ 0` that stand for the same point
and tangent as `X', N', L', -N Z` need six reductions. -/
theorem six_reductions_le_of_same_point (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {pX pN pL pZ : B K}
    (hZ : pZ ≠ 0) (hX : pX * (-(n * z)) ^ 2 = dblX x n l * pZ ^ 2)
    (hN : pN * (-(n * z)) ^ 3 = dblN x n l * pZ ^ 3)
    (hL : pL * (-(n * z)) ^ 4 = dblL x n l * pZ ^ 4) {k : ℕ}
    (h : k ∈ EnoughSteps [pX, pN, pL, pZ]) : 6 ≤ k := by
  have dvd : ∀ i : Fin 4, i ≠ 2 → X i ∣ dblX x n l * pZ ^ 2 → X i ∣ pZ := fun i hi hd => by
    refine X_prime.dvd_of_dvd_pow ((X_prime.dvd_or_dvd hd).resolve_left ?_)
    rintro ⟨g, hg⟩
    have := congrArg (eval ![0, 0, 1, 0]) hg
    fin_cases i <;> simp [dblX] at hi this
  obtain ⟨v, hv⟩ := dvd 1 (by decide) ⟨pX * n * z ^ 2, by linear_combination -hX⟩
  have hz : z ∣ n * v := hv ▸ dvd 3 (by decide) ⟨pX * n ^ 2 * z, by linear_combination -hX⟩
  obtain ⟨w, rfl⟩ := (X_prime.dvd_or_dvd hz).resolve_left (by simp [X_dvd_X])
  have hw : -w ≠ 0 := neg_ne_zero.2 fun h0 => hZ (by rw [hv, h0]; ring)
  have hnz : -(n * z) ≠ (0 : B K) := neg_ne_zero.2 (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have eX : pX = (-w) ^ 2 * dblX x n l :=
    mul_right_cancel₀ (pow_ne_zero 2 hnz) (by rw [hX, hv]; ring)
  have eN : pN = (-w) ^ 3 * dblN x n l :=
    mul_right_cancel₀ (pow_ne_zero 3 hnz) (by rw [hN, hv]; ring)
  have eL : pL = (-w) ^ 4 * dblL x n l :=
    mul_right_cancel₀ (pow_ne_zero 4 hnz) (by rw [hL, hv]; ring)
  obtain ⟨W, hW, hm⟩ := h
  refine six_reductions_le h2 h3 hw ⟨W, hW, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm ⊢
  refine ⟨eX ▸ hm.1, eN ▸ hm.2.1, eL ▸ hm.2.2.1, W.neg_mem_iff.1 ?_⟩
  convert hm.2.2.2 using 1
  rw [hv]; ring

/-! ## The bounds are attained -/

/-- Four steps `g = N²`, `D = L² - 3 g X`, `X' = L² - 2 g X`, `N' = 2 L D + g²`. -/
theorem four_steps : ∃ W, ReachSum (inputs K (Fin 4)) 4 W ∧ l ^ 2 - 3 * n ^ 2 * x ∈ W ∧
    dblX x n l ∈ W ∧ dblN x n l ∈ W := by
  have old : ∀ {V : Submodule K (B K)} {w v : B K}, v ∈ V → v ∈ V ⊔ Submodule.span K {w} :=
    fun h => Submodule.mem_sup_left h
  have hx := X_mem_inputs (K := K) (0 : Fin 4)
  have hn := X_mem_inputs (K := K) (1 : Fin 4)
  have hl := X_mem_inputs (K := K) (2 : Fin 4)
  have s₁ := (ReachSum.base (V₀ := inputs K (Fin 4))).step (Submodule.mul_mem_mul hn hn)
  have hg := new_mem (inputs K (Fin 4)) (n * n)
  have s₂ := s₁.step (Submodule.sub_mem _ (Submodule.mul_mem_mul (old hl) (old hl))
    (intCast_mul_mem 3 (Submodule.mul_mem_mul hg (old hx))))
  have s₃ := s₂.step (Submodule.sub_mem _ (Submodule.mul_mem_mul (old (old hl)) (old (old hl)))
    (intCast_mul_mem 2 (Submodule.mul_mem_mul (old hg) (old (old hx)))))
  have s₄ := s₃.step (Submodule.add_mem _
    (intCast_mul_mem 2 (Submodule.mul_mem_mul (old (old (old hl))) (old (new_mem _ _))))
    (Submodule.mul_mem_mul (old (old hg)) (old (old hg))))
  refine ⟨_, s₄, ?_, ?_, ?_⟩
  · convert old (old (new_mem _ _)) using 1
    push_cast; ring
  · convert old (new_mem _ _) using 1
    rw [dblX]; push_cast; ring
  · convert new_mem _ _ using 1
    rw [dblN]; push_cast; ring

/-- The fifth step `L' = D² + L N'`. -/
theorem five_steps : ∃ W, ReachSum (inputs K (Fin 4)) 5 W ∧ dblX x n l ∈ W ∧ dblN x n l ∈ W ∧
    dblL x n l ∈ W := by
  obtain ⟨W, hW, hD, hX, hN⟩ := four_steps (K := K)
  refine ⟨_, hW.step (w := dblL x n l) ?_, Submodule.mem_sup_left hX, Submodule.mem_sup_left hN,
    new_mem _ _⟩
  rw [dblL, pow_two]
  exact Submodule.add_mem _ (Submodule.mul_mem_mul hD hD)
    (Submodule.mul_mem_mul (hW.base_le (X_mem_inputs _)) hN)

theorem ReachSum.step_Z {k : ℕ} {W : Submodule K (B K)} (h : ReachSum (inputs K (Fin 4)) k W) :
    ReachSum (inputs K (Fin 4)) (k + 1) (W ⊔ Submodule.span K {n * z}) :=
  h.step (Submodule.mul_mem_mul (h.base_le (X_mem_inputs _)) (h.base_le (X_mem_inputs _)))

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- STATUS: Six is exactly the least number of reductions for `X', N', L', N Z`. -/
theorem isLeast_six_reductions :
    IsLeast (EnoughSteps [dblX x n l, dblN x n l, dblL x n l, (n * z : B K)]) 6 := by
  refine ⟨?_, fun _ h => six_reductions_le h2 h3 one_ne_zero (by simpa using h)⟩
  obtain ⟨W, hW, hX, hN, hL⟩ := five_steps (K := K)
  exact ⟨_, hW.step_Z, by simp [Submodule.mem_sup_left, new_mem, hX, hN, hL]⟩

/-- STATUS: Five is exactly the least number of reductions for `X', N', L'`. -/
theorem isLeast_five_reductions_without_Z :
    IsLeast (EnoughSteps [dblX x n l, dblN x n l, (dblL x n l : B K)]) 5 := by
  refine ⟨?_, fun _ h => five_reductions_le_without_Z h2 h3 one_ne_zero (by simpa using h)⟩
  obtain ⟨W, hW, hX, hN, hL⟩ := five_steps (K := K)
  exact ⟨_, hW, by simp [hX, hN, hL]⟩

/-- STATUS: Five is exactly the least number of reductions for `X', N', N Z`. -/
theorem isLeast_five_reductions_without_L :
    IsLeast (EnoughSteps [dblX x n l, dblN x n l, (n * z : B K)]) 5 := by
  refine ⟨?_, fun _ h => five_reductions_le_without_L h2 h3 one_ne_zero (by simpa using h)⟩
  obtain ⟨W, hW, -, hX, hN⟩ := four_steps (K := K)
  exact ⟨_, hW.step_Z, by simp [Submodule.mem_sup_left, new_mem, hX, hN]⟩

/-- STATUS: Four is exactly the least number of reductions for `X', N'`. -/
theorem isLeast_four_reductions : IsLeast (EnoughSteps [dblX x n l, (dblN x n l : B K)]) 4 := by
  refine ⟨?_, fun _ h => four_reductions_le_without_L_Z h2 h3 one_ne_zero (by simpa using h)⟩
  obtain ⟨W, hW, -, hX, hN⟩ := four_steps (K := K)
  exact ⟨_, hW, by simp [hX, hN]⟩

end

end NistP.LowerBound
