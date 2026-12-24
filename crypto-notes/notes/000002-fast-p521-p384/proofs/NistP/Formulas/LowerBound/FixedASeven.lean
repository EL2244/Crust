import NistP.Formulas.LowerBound.TopFormsDescent

/-!
# A fixed coefficient `a ≠ 0`: seven multiplications at scale 1

Let `a ≠ 0` be fixed and known to the program (`a = -3`, say), and `b` free, so that `X, N, Z` are free variables and
`L = 3 X² + a Z⁴`. In the model of `NistP.Formulas.LowerBound.Programs` the targets `X', N', L', N Z` need seven multiplications, as
for a free `a`. The first three need six even if every polynomial of weight at most four, for the weights 2, 3, 1 of
`X, N, Z`, is given: `Z²`, `a Z⁴`, `X²` and `N Z` among them.

**The proof.** `N Z` is a product of inputs and can be taken first. For the rest, compare the forms of highest weight: three
products give no combination of the targets but `X'`, and after it a fourth gives no combination of the others. At `Z = 0`
most of these forms are monomials; `a ≠ 0` is used to see that `N'` does not split and that `L'` is no multiple of `X'²`.

**Not covered.** Scales `u` that are not constants, a fixed `b` (one curve), `a = 0` (`six_products_of_a_zero`), `Z = 1`
(`five_products_of_fixed_a`), inputs of higher weight other than `N²`, several doublings together, division, branches.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

/-- A computed value that is given from the start saves a product. -/
theorem Reach.first {A : Type*} [CommRing A] [Algebra K A] {V₀ V₁ V : Submodule K A} {k : ℕ} (h : Reach V₀ k V)
    (le : V₀ ≤ V₁) {y : A} (hy : y ∈ V) (hn : y ∉ V₀) (h₁ : y ∈ V₁) : ∃ j W, k = j + 1 ∧ Reach V₁ j W ∧ V ≤ W := by
  induction h with
  | base => exact absurd hy hn
  | @step k V f g h hf hg ih =>
    by_cases hV : y ∈ V
    · obtain ⟨j, W, rfl, hW, hle⟩ := ih hV
      exact ⟨j + 1, _, rfl, hW.step (hle hf) (hle hg), sup_le_sup_right hle _⟩
    · obtain ⟨W, hW, hle⟩ := h.map (RingHom.id A) id (fun _ _ => rfl) (W₀ := V₁) fun v hv => le hv
      exact ⟨k, W, rfl, hW, (step_le hy hV).trans (sup_le (fun v hv => hle v hv)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (hW.base_le h₁)))⟩

local notation "x" => (X 0 : XNZ _)
local notation "n" => (X 1 : XNZ _)
local notation "z" => (X 2 : XNZ _)

/-- All polynomials of weight at most four, for the weights 2, 3, 1 of `X, N, Z`. -/
noncomputable def weightFour (K : Type*) [Field K] : Submodule K (XNZ K) :=
  Submodule.span K {1, z, x, z ^ 2, n, x * z, z ^ 3, x ^ 2, x * z ^ 2, z ^ 4, n * z}

section
open TopForms

theorem G_x : G (x : XNZ K) = Polynomial.X ^ 2 := by simp [G]
theorem G_n : G (n : XNZ K) = Polynomial.C Polynomial.X * Polynomial.X ^ 3 := by simp [G]
theorem G_z : G (z : XNZ K) = Polynomial.C (Polynomial.C Polynomial.X) * Polynomial.X := by simp [G]

theorem G_weightFour : ∀ f ∈ weightFour K, G f ∈ Low K := fun f hf => by
  refine (Submodule.span_le (p := (Low K).comap G.toLinearMap)).2 ?_ hf
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨⟨_, rfl⟩, ?_⟩ <;>
    simp only [AlgHom.toLinearMap_apply, map_one, map_mul, map_pow, G_x, G_n, G_z] <;> compute_degree!

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {a : K} (ha : a ≠ 0) {l : XNZ K} (hl : l = 3 * x ^ 2 + C a * z ^ 4)
  {V₀ W : Submodule K (XNZ K)} {k : ℕ}
include h2 h3 ha hl

theorem weightFour_bounds (h₀ : V₀ ≤ weightFour K) (h : Reach V₀ k W) (hX : dblX x n l ∈ W) :
    (dblN x n l ∈ W → 5 ≤ k) ∧ (dblL x n l ∈ W → 5 ≤ k) ∧
      (dblN x n l ∈ W → dblL x n l ∈ W → 6 ≤ k ∧ (dblN x n l ^ 2 ∈ W → 7 ≤ k)) := by
  obtain ⟨V, hV, hm⟩ := h.map (B := Polynomial (S K)) (K' := K) G.toRingHom id (fun c y => by simp) (W₀ := Low K)
    fun f hf => G_weightFour f (h₀ hf)
  have Gl : G l = Polynomial.C (fL a) * Polynomial.X ^ 4 := by
    have : G (C a : XNZ K) = Polynomial.C (Polynomial.C (Polynomial.C a)) := by simp [G]
    simp only [hl, fL, map_add, map_mul, map_pow, map_ofNat, G_x, G_z, this]; ring
  have eX : G (dblX x n l) = tX a := by
    simp only [tX, fX, dblX, map_sub, map_mul, map_pow, map_ofNat, map_one, G_x, G_n, Gl]; ring
  have eN : G (dblN x n l) = tN a := by
    simp only [tN, fN, dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, G_x, G_n, Gl]; ring
  have eL : G (dblL x n l) = tL a := by
    simp only [tL, fL', dblL, dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, G_x, G_n, Gl]; ring
  have mX : tX a ∈ V := eX ▸ hm _ hX
  have mN : dblN x n l ∈ W → tN a ∈ V := fun h => eN ▸ hm _ h
  have mL : dblL x n l ∈ W → tL a ∈ V := fun h => eL ▸ hm _ h
  have mS : dblN x n l ^ 2 ∈ W → tN a ^ 2 ∈ V := fun h => by rw [← eN, ← map_pow]; exact hm _ h
  refine ⟨fun hN => bound h2 h3 ha (m := 0) hV mX ![tN a] (fun i => by fin_cases i; exact mN hN) fun α c hc => ?_,
    fun hL => bound h2 h3 ha (m := 0) hV mX ![tL a] (fun i => by fin_cases i; exact mL hL) fun α c hc => ?_,
    fun hN hL => ⟨bound h2 h3 ha (m := 1) hV mX ![tN a, tL a] (fun i => by fin_cases i; exacts [mN hN, mL hL])
      fun α c hc => ?_, fun hS => bound h2 h3 ha (m := 2) hV mX ![tN a, tL a, tN a ^ 2]
        (fun i => by fin_cases i; exacts [mN hN, mL hL, mS hS]) fun α c hc => ?_⟩⟩
  · simpa using high_comb h2 h3 (a := a) (α := α) (β := c 0) (γ := 0) (δ := 0)
      fun h0 => hc (by ext i; fin_cases i; exact h0.1)
  · simpa using high_comb h2 h3 (a := a) (α := α) (β := 0) (γ := c 0) (δ := 0)
      fun h0 => hc (by ext i; fin_cases i; exact h0.2.1)
  · simpa [add_assoc] using high_comb h2 h3 (a := a) (α := α) (β := c 0) (γ := c 1) (δ := 0)
      fun h0 => hc (by ext i; fin_cases i; exacts [h0.1, h0.2.1])
  · simpa [add_assoc, Fin.sum_univ_three] using high_comb h2 h3 (a := a) (α := α) (β := c 0) (γ := c 1) (δ := c 2)
      fun h0 => hc (by ext i; fin_cases i; exacts [h0.1, h0.2.1, h0.2.2])

/-- STATUS: Over any field of characteristic not 2 or 3 and for any fixed `a ≠ 0`, with `X, N, Z` free and
`L = 3 X² + a Z⁴`, the values `X', N', L'` of the double at scale 1 need at least six multiplications, even if all polynomials
of weight at most four (`Z²`, `a Z⁴`, `X²`, `N Z` among them) are given as inputs. -/
theorem six_le_of_weightFour (h₀ : V₀ ≤ weightFour K) (h : Reach V₀ k W) (hX : dblX x n l ∈ W)
    (hN : dblN x n l ∈ W) (hL : dblL x n l ∈ W) : 6 ≤ k :=
  ((weightFour_bounds h2 h3 ha hl h₀ h hX).2.2 hN hL).1

/-- STATUS: From the same inputs, `X'` with `N'` alone, or with `L'` alone, needs at least five multiplications. -/
theorem five_le_of_weightFour (h₀ : V₀ ≤ weightFour K) (h : Reach V₀ k W) (hX : dblX x n l ∈ W)
    (hN : dblN x n l ∈ W ∨ dblL x n l ∈ W) : 5 ≤ k :=
  hN.elim (weightFour_bounds h2 h3 ha hl h₀ h hX).1 (weightFour_bounds h2 h3 ha hl h₀ h hX).2.1

/-- STATUS: For any fixed `a ≠ 0` the values `X', N', L', ± N Z` at scale 1 need at least seven multiplications, from any inputs
of weight at most four of which `N Z` is no combination. -/
theorem seven_le_of_fixed_a (h₀ : V₀ ≤ weightFour K) (hn : n * z ∉ V₀) (h : Reach V₀ k W) (hX : dblX x n l ∈ W)
    (hN : dblN x n l ∈ W) (hL : dblL x n l ∈ W) (hZ : n * z ∈ W) : 7 ≤ k := by
  obtain ⟨j, V, rfl, hV, le⟩ := h.first h₀ hZ hn (Submodule.subset_span (by simp))
  exact Nat.succ_le_succ (six_le_of_weightFour h2 h3 ha hl le_rfl hV (le hX) (le hN) (le hL))

/-- STATUS: A state that also carries `N²`, and hands on `N'²`, needs seven multiplications too. -/
theorem seven_le_with_N_sq (h₀ : V₀ ≤ weightFour K ⊔ Submodule.span K {n * n}) (hn : n * z ∉ V₀) (h : Reach V₀ k W)
    (hX : dblX x n l ∈ W) (hN : dblN x n l ∈ W) (hL : dblL x n l ∈ W) (hZ : n * z ∈ W)
    (hS : dblN x n l ^ 2 ∈ W) : 7 ≤ k := by
  obtain ⟨j, V, rfl, hV, le⟩ := h.first h₀ hZ hn (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
  have m : n ∈ weightFour K := Submodule.subset_span (by simp)
  have := ((weightFour_bounds h2 h3 ha hl le_rfl ((Reach.base.step m m).trans hV) (le hX)).2.2 (le hN) (le hL)).2
    (le hS)
  omega

end

theorem mem_weightFour (a : K) : 3 * x ^ 2 + C a * z ^ 4 ∈ weightFour K := by
  have h₁ : x ^ 2 ∈ weightFour K := Submodule.subset_span (by simp)
  have h₂ : z ^ 4 ∈ weightFour K := Submodule.subset_span (by simp)
  have := add_mem ((weightFour K).smul_mem 3 h₁) ((weightFour K).smul_mem a h₂)
  simpa [smul_eq_C_mul, map_ofNat] using this

/-- The longest state of these theorems: `X, N, L, Z, Z², a Z⁴, N²`. -/
theorem nz_notMem (a : K) : n * z ∉ Submodule.span K
    ({1, x, n, 3 * x ^ 2 + C a * z ^ 4, z, z ^ 2, C a * z ^ 4, n * n} : Set (XNZ K)) := fun h => by
  let φ : XNZ K →ₗ[K] K := (aeval ![0, 1, 1]).toLinearMap - (aeval ![0, 1, 0]).toLinearMap
    - (aeval ![0, 0, 1]).toLinearMap + (aeval ![0, 0, 0]).toLinearMap
  have : φ (n * z) = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ h
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [φ]
  simp [φ] at this

/-- STATUS: A program for all curves that is given `a` as a further input needs seven multiplications too, at scale 1: here
`X, N, Z, a` are the free variables `X 0, X 1, X 2, X 3`. -/
theorem seven_le_with_a_input (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {l : MvPolynomial (Fin 4) K}
    (hl : l = 3 * X 0 ^ 2 + X 3 * X 2 ^ 4) {k : ℕ} {W : Submodule K (MvPolynomial (Fin 4) K)}
    (h : Reach (Submodule.span K {1, X 0, X 1, l, X 2, X 3}) k W) (hX : dblX (X 0) (X 1) l ∈ W)
    (hN : dblN (X 0) (X 1) l ∈ W) (hL : dblL (X 0) (X 1) l ∈ W) (hZ : X 1 * X 2 ∈ W) : 7 ≤ k := by
  let φ : MvPolynomial (Fin 4) K →ₐ[K] XNZ K := aeval ![x, n, z, 1]
  have φl : φ l = 3 * x ^ 2 + C 1 * z ^ 4 := by simp [hl, φ, map_ofNat]
  obtain ⟨V, hV, m⟩ := h.map φ.toRingHom id (fun c y => by simp)
    (W₀ := Submodule.span K {1, x, n, 3 * x ^ 2 + C 1 * z ^ 4, z}) fun f hf => by
      refine (Submodule.span_le (p := (Submodule.span K {1, x, n, 3 * x ^ 2 + C 1 * z ^ 4, z}).comap
        φ.toLinearMap)).2 ?_ hf
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> refine Submodule.subset_span ?_ <;>
        first | simp [φl]; done | simp [φ]
  refine seven_le_of_fixed_a h2 h3 one_ne_zero rfl (Submodule.span_le.2 ?_)
    (fun h => nz_notMem (1 : K) (Submodule.span_mono ?_ h)) hV ?_ ?_ ?_ (by simpa [φ] using m _ hZ)
  · rintro _ (rfl | rfl | rfl | rfl | rfl)
    exacts [Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp),
      mem_weightFour _, Submodule.subset_span (by simp)]
  · rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp
  · rw [← φl]; simpa [φ, dblX, map_ofNat] using m _ hX
  · rw [← φl]; simpa [φ, dblN, map_ofNat] using m _ hN
  · rw [← φl]; simpa [φ, dblL, dblN, map_ofNat] using m _ hL

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a : Kˣ)
include h2 h3

/-- STATUS: For a fixed `a ≠ 0`, seven is exactly the least number of multiplications for `X', N', L', N Z` from `X, N, L, Z`
at scale 1. -/
theorem isLeast_seven_fixed_a : IsLeast {k | ∃ W, Reach (fixedInputs a) k W ∧ dblX x n (tangentL a) ∈ W ∧
    dblN x n (tangentL a) ∈ W ∧ dblL x n (tangentL a) ∈ W ∧ n * z ∈ W} 7 := by
  constructor
  · obtain ⟨ps, W, hk, hW, -, hm⟩ := exists_seven_fixed h2 h3 (a := a)
    exact ⟨W, reach_iff_program.2 ⟨ps, hk, hW⟩, hm⟩
  · rintro k ⟨W, hW, hX, hN, hL, hZ⟩
    refine seven_le_of_fixed_a h2 h3 a.ne_zero rfl (Submodule.span_le.2 ?_)
      (fun h => nz_notMem (a : K) (Submodule.span_mono ?_ h)) hW hX hN hL hZ
    · rintro _ (rfl | rfl | rfl | rfl | rfl)
      exacts [Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp),
        mem_weightFour _, Submodule.subset_span (by simp)]
    · rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp [tangentL]

/-- STATUS: For a fixed `a ≠ 0`, six is exactly the least number of multiplications for `X', N', L'` from `X, N, L, Z²` at
scale 1. -/
theorem isLeast_six_with_Z_sq : IsLeast {k | ∃ W, Reach (Submodule.span K {1, x, n, tangentL a, z ^ 2}) k W ∧
    dblX x n (tangentL a) ∈ W ∧ dblN x n (tangentL a) ∈ W ∧ dblL x n (tangentL a) ∈ W} 6 := by
  constructor
  · obtain ⟨W₀, h₀, m₀⟩ := (isLeast_six_without_Z h2 h3).1
    let φ : B K →ₐ[K] XNZ K := aeval ![x, n, tangentL a, 0]
    obtain ⟨W, hW, m⟩ := h₀.map φ.toRingHom id (fun c y => by simp)
      (W₀ := Submodule.span K {1, x, n, tangentL a, z ^ 2}) fun f hf => by
        refine (Submodule.span_le (p := (Submodule.span K {1, x, n, tangentL a, z ^ 2}).comap φ.toLinearMap)).2 ?_ hf
        rintro _ (rfl | ⟨i, rfl⟩)
        · exact Submodule.subset_span (by simp)
        · fin_cases i
          exacts [Submodule.subset_span (by simp [φ]), Submodule.subset_span (by simp [φ]),
            Submodule.subset_span (by simp [φ]), by simp [φ]]
    exact ⟨W, hW, by simpa [φ, dblX, map_ofNat] using m _ (m₀ (dblX (X 0) (X 1) (X 2)) (by simp)),
      by simpa [φ, dblN, map_ofNat] using m _ (m₀ (dblN (X 0) (X 1) (X 2)) (by simp)),
      by simpa [φ, dblL, dblN, map_ofNat] using m _ (m₀ (dblL (X 0) (X 1) (X 2)) (by simp))⟩
  · rintro k ⟨W, hW, hX, hN, hL⟩
    refine six_le_of_weightFour h2 h3 a.ne_zero rfl (Submodule.span_le.2 ?_) hW hX hN hL
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    exacts [Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp),
      mem_weightFour _, Submodule.subset_span (by simp)]

end NistP.LowerBound
