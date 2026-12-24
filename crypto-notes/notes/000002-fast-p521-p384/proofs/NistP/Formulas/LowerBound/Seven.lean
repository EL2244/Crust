import NistP.Formulas.LowerBound.Scaled
import NistP.Formulas.Over
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Seven multiplications are the least for a doubling from `(X, N, L, Z)`

A point `x = X / Z²`, `y = N / (2 Z³)` of `y² = x³ + a x + b` is kept with the numerator
`L = 3 X² + a Z⁴` of its tangent's slope. Its double is `(X', N', L', Z')` with

  `X' = L² - 2 N² X`, `N' = 2 L³ - 6 L N² X + N⁴`, `L' = (L² - 3 N² X)² + L N'`, `Z' = -N Z`

(`double_over`), or `(u² X', u³ N', u⁴ L', u Z')` for any scale `u ≠ 0`. This file shows that a
program without division that computes these four polynomials in the *free* variables
`X, N, L, Z` needs seven multiplications, at any polynomial scale `u`, and that seven are enough.

**What is covered.** The model of `NistP.Formulas.LowerBound.Programs`: additions and constants of
the field are free, squarings count as multiplications, factors may be inhomogeneous. Free variables mean
identities for all `a` and `b` at once, since the inputs determine both.

**What is not covered.** Programs that use a fixed `a`, such as `-3`, or are right on one curve
only: the theorem is no optimality result for P-384 or P-521, and for a fixed `a`
see `NistP.Formulas.LowerBound.FixedASeven`, for one curve `CurveSeven` and `CurveSevenScales`. (For `a = 0` six multiplications can be enough, `six_products_of_a_zero`; for `a = -3`, `Z = 1`
and a square root of 3 in the field, as for P-384, five give `X', N', L'`,
`five_products_of_fixed_a`; in both the multiplication by the root is free in this model.) Also not
covered: `a` or `b` as further inputs; other or longer states, such as one that also carries `N²`
or `a Z⁴`; several doublings computed together; division (`five_operations_with_division`);
branches and tables; finer costs, such as the split into multiplications and squarings (3M + 4S exists as
well as 4M + 3S), reductions or depth.

**Formulas in the literature** have eight multiplications: modified Jacobian coordinates (Cohen, Miyaji, Ono 1998,
4M + 4S), the slope as a coordinate (Al Musa 2018, 5M + 3S) and, for `a = -3`, 3M + 5S (Bernstein 2001).

**The proof.** `Z'` costs one multiplication: substitute for `Z` so that the first factor that contains
it becomes a constant (`remove_Z`; Pan's substitution method). For the rest, four multiplications give at most one linear combination
of the three targets, up to a constant factor (`four`), and each further multiplication adds at most one.
-/
namespace NistP.LowerBound

open MvPolynomial

/-- STATUS: The polynomials `dblX, dblN, dblL` and `-N Z` of the lower bound are the double of the
point and the numerator of its tangent's slope, on any curve `y² = x³ + a x + b` in characteristic not 2, if
`X = x Z²`, `N = 2 y Z³`, `L = 3 X² + a Z⁴` and `N Z ≠ 0`. -/
theorem double_over {F : Type*} [Field F] [DecidableEq F] {a b : F} (h2 : (2 : F) ≠ 0)
    {P : Pt a b} {x n l z : F} (h : Over P z x n) (hl : l = 3 * x ^ 2 + a * z ^ 4)
    (hz : n * z ≠ 0) :
    Over (P + P) (-(n * z)) (dblX x n l) (dblN x n l) ∧
      dblL x n l = 3 * dblX x n l ^ 2 + a * (-(n * z)) ^ 4 := by
  obtain ⟨h₁, h₂⟩ := h.tangent h2 (L₂ := 2 * l) (f' := -(n * z)) (X := dblX x n l)
    (N := dblN x n l) (by rw [hl]) (-1) (-n) (-2 * l) (neg_ne_zero.2 hz) (by ring) (by ring)
    (by ring) (by rw [dblX]; ring) (by rw [dblX, dblN]; ring)
  refine ⟨h₁, mul_left_cancel₀ h2 ?_⟩
  rw [h₂, dblL, dblX]; ring

variable {K : Type*} [Field K]

/-- Polynomials in `X, N, L, Z`. -/
abbrev B (K : Type*) [Field K] := MvPolynomial (Fin 4) K

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

/-- Polynomials without `Z`. -/
noncomputable def incl : A K →ₐ[K] B K := aeval ![x, n, l]

/-- The substitution of `p` for `Z`. -/
noncomputable def substZ (p : A K) : B K →ₐ[K] A K := aeval ![X 0, X 1, X 2, p]

theorem substZ_incl (p v : A K) : substZ p (incl v) = v := by
  have : (substZ p).comp incl = AlgHom.id K (A K) := by
    ext1 i; fin_cases i <;> simp [substZ, incl]
  exact DFunLike.congr_fun this v

theorem substZ_x (p : A K) : substZ p x = X 0 := by simp [substZ]
theorem substZ_n (p : A K) : substZ p n = X 1 := by simp [substZ]
theorem substZ_l (p : A K) : substZ p l = X 2 := by simp [substZ]
theorem substZ_z (p : A K) : substZ p z = p := by simp [substZ]

/-- Either `Z` has not been in a factor yet, or there is a first factor `c Z + p`; making it the
constant `t` saves that product. -/
theorem remove_Z {k : ℕ} {W : Submodule K (B K)} (h : Reach (inputs K (Fin 4)) k W) :
    (∃ V, Reach (inputs K (Fin 3)) k V ∧ ∀ w ∈ W, ∃ v ∈ V, ∃ c : K, w = incl v + c • z) ∨
    ∃ (p : A K) (c : K) (j : ℕ), c ≠ 0 ∧ k = j + 1 ∧ ∀ t : K,
      ∃ V, Reach (inputs K (Fin 3)) j V ∧ ∀ w ∈ W, substZ (c⁻¹ • (C t - p)) w ∈ V := by
  induction h with
  | base =>
    refine .inl ⟨_, .base, fun w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | ⟨i, rfl⟩
      · exact ⟨1, one_mem_inputs, 0, by simp⟩
      · fin_cases i
        · exact ⟨X 0, X_mem_inputs _, 0, by simp [incl]⟩
        · exact ⟨X 1, X_mem_inputs _, 0, by simp [incl]⟩
        · exact ⟨X 2, X_mem_inputs _, 0, by simp [incl]⟩
        · exact ⟨0, Submodule.zero_mem _, 1, by simp⟩
    | zero => exact ⟨0, Submodule.zero_mem _, 0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨v, hv, c, rfl⟩ := hf
      obtain ⟨v', hv', c', rfl⟩ := hg
      exact ⟨v + v', Submodule.add_mem _ hv hv', c + c', by rw [map_add, add_smul]; abel⟩
    | smul a f _ hf =>
      obtain ⟨v, hv, c, rfl⟩ := hf
      exact ⟨a • v, Submodule.smul_mem _ a hv, a * c, by rw [map_smul, smul_add, smul_smul]⟩
  | @step k W f g _ hf hg ih =>
    rcases ih with ⟨V, hV, hW⟩ | ⟨p, c, j, hc, rfl, hW⟩
    · have first : ∀ f g, f ∈ W → g ∈ W → ∀ v ∈ V, ∀ c : K, c ≠ 0 → f = incl v + c • z →
          ∀ t : K, ∀ w ∈ W ⊔ Submodule.span K {f * g}, substZ (c⁻¹ • (C t - v)) w ∈ V := by
        intro f g hf hg v hv c hc e t w hw
        have hz : c⁻¹ • (C t - v) ∈ V :=
          V.smul_mem _ (V.sub_mem (hV.base_le (C_mem_inputs t)) hv)
        have old : ∀ w ∈ W, substZ (c⁻¹ • (C t - v)) w ∈ V := fun w hw => by
          obtain ⟨v', hv', c', rfl⟩ := hW w hw
          rw [map_add, map_smul, substZ_incl, substZ_z]
          exact V.add_mem hv' (V.smul_mem _ hz)
        obtain ⟨a, w', hw', rfl⟩ := mem_step.1 hw
        have ef : substZ (c⁻¹ • (C t - v)) f = C t := by
          rw [e, map_add, map_smul, substZ_incl, substZ_z, smul_inv_smul₀ hc, add_sub_cancel]
        rw [map_add, map_smul, map_mul, ef, ← smul_eq_C_mul]
        exact V.add_mem (V.smul_mem _ (V.smul_mem _ (old g hg))) (old w' hw')
      obtain ⟨v₁, hv₁, c₁, e₁⟩ := hW f hf
      obtain ⟨v₂, hv₂, c₂, e₂⟩ := hW g hg
      by_cases h₁ : c₁ = 0
      · by_cases h₂ : c₂ = 0
        · refine .inl ⟨_, hV.step hv₁ hv₂, fun w hw => ?_⟩
          obtain ⟨a, w', hw', rfl⟩ := mem_step.1 hw
          obtain ⟨v, hv, c, rfl⟩ := hW w' hw'
          refine ⟨_, mem_step.2 ⟨a, v, hv, rfl⟩, c, ?_⟩
          simp [e₁, e₂, h₁, h₂, add_assoc]
        · exact .inr ⟨v₂, c₂, k, h₂, rfl, fun t =>
            ⟨V, hV, mul_comm f g ▸ first g f hg hf v₂ hv₂ c₂ h₂ e₂ t⟩⟩
      · exact .inr ⟨v₁, c₁, k, h₁, rfl, fun t => ⟨V, hV, first f g hf hg v₁ hv₁ c₁ h₁ e₁ t⟩⟩
    · refine .inr ⟨p, c, j + 1, hc, rfl, fun t => ?_⟩
      obtain ⟨V, hV, hW⟩ := hW t
      refine ⟨_, hV.step (hW f hf) (hW g hg), fun w hw => ?_⟩
      obtain ⟨a, w', hw', rfl⟩ := mem_step.1 hw
      exact mem_step.2 ⟨a, _, hW w' hw', by rw [map_add, map_smul, map_mul]⟩

/-- Over an infinite field some value of the constant keeps the scale from vanishing. -/
theorem exists_substZ_ne_zero [Infinite K] {u : B K} (hu : u ≠ 0) (p : A K) {c : K} (hc : c ≠ 0) :
    ∃ t : K, substZ (c⁻¹ • (C t - p)) u ≠ 0 := by
  by_contra hall
  push Not at hall
  let ψ : B K →ₐ[K] Polynomial (A K) := aeval ![Polynomial.C (X 0), Polynomial.C (X 1),
    Polynomial.C (X 2), Polynomial.C (C c⁻¹) * (Polynomial.X - Polynomial.C p)]
  have hC : ∀ a : K, ψ (C a) = Polynomial.C (C a) := fun a => by
    simp [ψ, Polynomial.algebraMap_apply]
  have eval_ψ : ∀ (t : K) (w : B K), (ψ w).eval (C t) = substZ (c⁻¹ • (C t - p)) w := by
    intro t w
    induction w using MvPolynomial.induction_on with
    | C a => rw [hC]; simp [substZ]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hf]
      fin_cases i <;> simp [ψ, substZ, smul_eq_C_mul]
  have back : ∀ w : B K, (ψ w).eval₂ (incl : A K →ₐ[K] B K).toRingHom (C c * z + incl p) = w := by
    intro w
    induction w using MvPolynomial.induction_on with
    | C a => rw [hC]; simp [incl]
    | add f g hf hg => rw [map_add, Polynomial.eval₂_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, Polynomial.eval₂_mul, hf]
      congr 1
      fin_cases i
      · simp [ψ, incl]
      · simp [ψ, incl]
      · simp [ψ, incl]
      · simp [ψ, incl, Polynomial.eval₂_sub, ← mul_assoc, ← map_mul, hc]
  have h0 : ψ u = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine (Set.infinite_range_of_injective (C_injective (Fin 3) K)).mono ?_
    rintro _ ⟨t, rfl⟩
    exact (eval_ψ t u).trans (hall t)
  exact hu (by rw [← back u, h0, Polynomial.eval₂_zero])

theorem substZ_targets (p : A K) (u : B K) :
    substZ p (u ^ 2 * dblX x n l) = substZ p u ^ 2 * dblX (X 0) (X 1) (X 2) ∧
    substZ p (u ^ 3 * dblN x n l) = substZ p u ^ 3 * dblN (X 0) (X 1) (X 2) ∧
    substZ p (u ^ 4 * dblL x n l) = substZ p u ^ 4 * dblL (X 0) (X 1) (X 2) := by
  simp only [dblX, dblN, dblL, map_add, map_sub, map_mul, map_pow, map_ofNat, substZ_x, substZ_n,
    substZ_l, and_self]

/-- From four variables to three; `u N Z` costs one product. -/
theorem reduce [Infinite K] {u : B K} (hu : u ≠ 0) {k : ℕ} {W : Submodule K (B K)}
    (h : Reach (inputs K (Fin 4)) k W) :
    ∃ j V p, Reach (inputs K (Fin 3)) j V ∧ substZ p u ≠ 0 ∧ (∀ w ∈ W, substZ p w ∈ V) ∧ j ≤ k ∧
      (u * n * z ∈ W → j + 1 ≤ k) := by
  rcases remove_Z h with ⟨V, hV, hW⟩ | ⟨p, c, j, hc, rfl, hW⟩
  · obtain ⟨t, ht⟩ := exists_substZ_ne_zero hu 0 one_ne_zero
    refine ⟨k, V, _, hV, ht, fun w hw => ?_, le_rfl, fun hz => ?_⟩
    · obtain ⟨v, hv, c, rfl⟩ := hW w hw
      rw [map_add, map_smul, substZ_incl, substZ_z, sub_zero]
      exact V.add_mem hv (V.smul_mem _ (V.smul_mem _ (hV.base_le (C_mem_inputs t))))
    · obtain ⟨v, -, c, e⟩ := hW _ hz
      have hv : v = 0 := by
        have := congrArg (substZ 0) e
        rw [map_mul, map_add, map_smul, substZ_incl, substZ_z] at this
        simpa using this.symm
      rw [hv, map_zero, zero_add, smul_eq_C_mul] at e
      have e' : u * n = C c := mul_right_cancel₀ (X_ne_zero _) e
      have hc : c = 0 := by simpa using (congrArg constantCoeff e').symm
      rw [hc, map_zero] at e'
      exact absurd e' (mul_ne_zero hu (X_ne_zero _))
  · obtain ⟨t, ht⟩ := exists_substZ_ne_zero hu p hc
    obtain ⟨V, hV, hW⟩ := hW t
    exact ⟨j, V, _, hV, ht, hW, Nat.le_succ j, fun _ => le_rfl⟩

/-- All four bounds at once. -/
theorem bounds (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : B K} (hu : u ≠ 0) {k : ℕ}
    {W : Submodule K (B K)} (h : Reach (inputs K (Fin 4)) k W) (hX : u ^ 2 * dblX x n l ∈ W)
    (hN : u ^ 3 * dblN x n l ∈ W) :
    ∃ j, j ≤ k ∧ (u * n * z ∈ W → j + 1 ≤ k) ∧ 5 ≤ j ∧ (u ^ 4 * dblL x n l ∈ W → 6 ≤ j) := by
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
  obtain ⟨j, V, p, hV, hp, hW, hj, hz⟩ := reduce hu' hW'
  obtain ⟨eX, eN, eL⟩ := substZ_targets p (MvPolynomial.map σ u)
  have mX := eX ▸ hW _ (by simpa [dblX, map_ofNat] using hm _ hX)
  have mN := eN ▸ hW _ (by simpa [dblN, map_ofNat] using hm _ hN)
  exact ⟨j, hj, fun h => hz (by simpa using hm _ h), five_le h2' h3' hp hV mX mN, fun h =>
    six_le h2' h3' hp hV mX mN (eL ▸ hW _ (by simpa [dblL, dblN, map_ofNat] using hm _ h))⟩

/-- The numbers of multiplications with which all of `S` can be computed from `X, N, L, Z`. -/
def Enough (S : List (B K)) : Set ℕ := {k | ∃ W, Reach (inputs K (Fin 4)) k W ∧ ∀ f ∈ S, f ∈ W}

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : B K} (hu : u ≠ 0) {k : ℕ}
include h2 h3 hu

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program that computes
`u² X', u³ N', u⁴ L', u N Z` from free `X, N, L, Z`, for any polynomial `u ≠ 0`, has at least
seven multiplications (additions and constants free, squarings counted as multiplications). -/
theorem seven_le (h : k ∈ Enough [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u ^ 4 * dblL x n l,
    u * n * z]) : 7 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  obtain ⟨j, -, hz, -, hL⟩ := bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))
  have := hz (hm _ (by simp))
  have := hL (hm _ (by simp))
  omega

/-- STATUS: Without `Z'` at least six multiplications, at any polynomial scale. -/
theorem six_le_without_Z
    (h : k ∈ Enough [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u ^ 4 * dblL x n l]) : 6 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  obtain ⟨j, hj, -, -, hL⟩ := bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))
  have := hL (hm _ (by simp))
  omega

/-- STATUS: Without `L'` at least six multiplications, at any polynomial scale. -/
theorem six_le_without_L
    (h : k ∈ Enough [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l, u * n * z]) : 6 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  obtain ⟨j, -, hz, h5, -⟩ := bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))
  have := hz (hm _ (by simp))
  omega

/-- STATUS: For `X'` and `N'` alone at least five multiplications, at any polynomial scale. -/
theorem five_le_without_L_Z (h : k ∈ Enough [u ^ 2 * dblX x n l, u ^ 3 * dblN x n l]) : 5 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  obtain ⟨j, hj, -, h5, -⟩ := bounds h2 h3 hu hW (hm _ (by simp)) (hm _ (by simp))
  omega

/-- STATUS: A straight-line program whose results on free `X, N, L, Z` include
`u² X', u³ N', u⁴ L'` and `u N Z` or `-u N Z` (so `-2 P` or `2 P`), `u ≠ 0`, contains at least
seven multiplications and squarings. -/
theorem seven_le_slpProducts (s : Slp) (hX : u ^ 2 * dblX x n l ∈ s.eval [x, n, l, z])
    (hN : u ^ 3 * dblN x n l ∈ s.eval [x, n, l, z]) (hL : u ^ 4 * dblL x n l ∈ s.eval [x, n, l, z])
    (hZ : u * n * z ∈ s.eval [x, n, l, z] ∨ -(u * n * z) ∈ s.eval [x, n, l, z]) :
    7 ≤ slpProducts s := by
  obtain ⟨W, hW, hm⟩ := Reach.slp (V₀ := inputs K (Fin 4)) one_mem_inputs s (inp := [x, n, l, z])
    (by simp [X_mem_inputs])
  refine seven_le h2 h3 hu ⟨W, hW, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hm _ hX, hm _ hN, hm _ hL, hZ.elim (hm _) fun h => W.neg_mem_iff.1 (hm _ h)⟩

end

theorem slpProducts_mem_enough (s : Slp) {S : List (B K)} (h : s.eval [x, n, l, z] = S) :
    slpProducts s ∈ Enough S := by
  obtain ⟨W, hW, hm⟩ := Reach.slp (V₀ := inputs K (Fin 4)) one_mem_inputs s (inp := [x, n, l, z])
    (by simp [X_mem_inputs])
  exact ⟨W, hW, h ▸ hm⟩

open Expr in
/-- `G = N², A = L², B = G X, D = A - 3 B, E = D², N' = E + (G - D + L) (G + D - L) + A`,
`X' = A - 2 B`: variables 4 to 10, five multiplications. -/
def commonLines : List Expr :=
  [sq (var 1), sq (var 2), mul (var 4) (var 0), sub (var 5) (smul 3 (var 6)), sq (var 7),
   add (add (var 8) (mul (add (sub (var 4) (var 7)) (var 2)) (sub (add (var 4) (var 7)) (var 2))))
     (var 5),
   sub (var 5) (smul 2 (var 6))]

/-- `L' = E + L N'`. -/
def lineL : Expr := .add (.var 8) (.mul (.var 2) (.var 9))
/-- `N Z`. -/
def lineZ : Expr := .mul (.var 1) (.var 3)

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- STATUS: Seven is exactly the least number of multiplications for `X', N', L', N Z`. -/
theorem isLeast_seven :
    IsLeast (Enough [dblX x n l, dblN x n l, dblL x n l, (n * z : B K)]) 7 :=
  ⟨slpProducts_mem_enough ⟨4, commonLines ++ [lineL, lineZ], [10, 9, 11, 12]⟩ (by
      simp [Slp.eval, Slp.runLines, Expr.eval, commonLines, lineL, lineZ, dblX, dblN, dblL]
      refine ⟨?_, ?_, ?_⟩ <;> ring),
    fun _ h => seven_le h2 h3 one_ne_zero (by simpa using h)⟩

/-- STATUS: Six is exactly the least number of multiplications for `X', N', L'`. -/
theorem isLeast_six_without_Z : IsLeast (Enough [dblX x n l, dblN x n l, (dblL x n l : B K)]) 6 :=
  ⟨slpProducts_mem_enough ⟨4, commonLines ++ [lineL], [10, 9, 11]⟩ (by
      simp [Slp.eval, Slp.runLines, Expr.eval, commonLines, lineL, dblX, dblN, dblL]
      refine ⟨?_, ?_, ?_⟩ <;> ring),
    fun _ h => six_le_without_Z h2 h3 one_ne_zero (by simpa using h)⟩

/-- STATUS: Six is exactly the least number of multiplications for `X', N', N Z`. -/
theorem isLeast_six_without_L : IsLeast (Enough [dblX x n l, dblN x n l, (n * z : B K)]) 6 :=
  ⟨slpProducts_mem_enough ⟨4, commonLines ++ [lineZ], [10, 9, 11]⟩ (by
      simp [Slp.eval, Slp.runLines, Expr.eval, commonLines, lineZ, dblX, dblN]
      refine ⟨?_, ?_⟩ <;> ring),
    fun _ h => six_le_without_L h2 h3 one_ne_zero (by simpa using h)⟩

/-- STATUS: Five is exactly the least number of multiplications for `X', N'`. -/
theorem isLeast_five : IsLeast (Enough [dblX x n l, (dblN x n l : B K)]) 5 :=
  ⟨slpProducts_mem_enough ⟨4, commonLines, [10, 9]⟩ (by
      simp [Slp.eval, Slp.runLines, Expr.eval, commonLines, dblX, dblN]
      refine ⟨?_, ?_⟩ <;> ring),
    fun _ h => five_le_without_L_Z h2 h3 one_ne_zero (by simpa using h)⟩

end

end NistP.LowerBound

/-! ## Where the bound stops -/
namespace NistP.LowerBound

variable {K : Type*} [Field K]

/-- STATUS: The bound fails for `a = 0`: where `L = 3 X²` and `r² = 3` in the field, six multiplications
(and a multiplication by `r`, free in this model) give `X', N', L', N Z`. -/
theorem six_products_of_a_zero {R : Type*} [CommRing R] [Algebra K R] {r : K} (hr : r ^ 2 = 3)
    (x n z l : R) (hl : l = 3 * x ^ 2) :
    ∃ W, Reach (Submodule.span K {1, x, n, l, z}) 6 W ∧
      dblX x n l ∈ W ∧ dblN x n l ∈ W ∧ dblL x n l ∈ W ∧ n * z ∈ W := by
  have new : ∀ (V : Submodule K R) (w : R), w ∈ V ⊔ Submodule.span K {w} := fun V w =>
    mem_step.2 ⟨1, 0, V.zero_mem, by simp⟩
  have old : ∀ {V : Submodule K R} {w v : R}, v ∈ V → v ∈ V ⊔ Submodule.span K {w} := fun h =>
    Submodule.mem_sup_left h
  have nat : ∀ {V : Submodule K R} (c : ℕ) {v : R}, v ∈ V → (c : R) * v ∈ V := fun c v h => by
    simpa using intCast_mul_mem (c : ℤ) h
  set V₀ : Submodule K R := Submodule.span K {1, x, n, l, z}
  have hx : x ∈ V₀ := Submodule.subset_span (by simp)
  have hn : n ∈ V₀ := Submodule.subset_span (by simp)
  have hl₀ : l ∈ V₀ := Submodule.subset_span (by simp)
  have hz : z ∈ V₀ := Submodule.subset_span (by simp)
  -- `c = L X`, `g = N²`, `X' = X (3 c - 2 g)`, `N' = (g - 3 c - r c) (g - 3 c + r c)`,
  -- `L' = 3 X'²`
  have s₁ := (Reach.base (V₀ := V₀)).step hl₀ hx
  have s₂ := s₁.step (old hn) (old hn)
  have hc := old (w := n * n) (new V₀ (l * x))
  have hg := new (V₀ ⊔ Submodule.span K {l * x}) (n * n)
  have s₃ := s₂.step (old (old hx)) (Submodule.sub_mem _ (nat 3 hc) (nat 2 hg))
  have hd := Submodule.sub_mem _ hg (nat 3 hc)
  have s₄ := s₃.step (old (Submodule.sub_mem _ hd (Submodule.smul_mem _ r hc)))
    (old (Submodule.add_mem _ hd (Submodule.smul_mem _ r hc)))
  have s₅ := s₄.step (old (new _ _)) (old (new _ _))
  have s₆ := s₅.step (old (old (old (old (old hn))))) (old (old (old (old (old hz)))))
  have hr' : algebraMap K R r ^ 2 = 3 := by rw [← map_pow, hr, map_ofNat]
  refine ⟨_, s₆, ?_, ?_, ?_, new _ _⟩
  · convert old (old (old (new _ _))) using 1
    rw [dblX, hl]; push_cast; ring
  · convert old (old (new _ _)) using 1
    rw [dblN, Algebra.smul_def, hl]; push_cast
    linear_combination 9 * x ^ 6 * hr'
  · convert nat 3 (old (new _ _)) using 1
    rw [dblL, dblN, hl]; push_cast; ring

/-- STATUS: The bound of six for `X', N', L'` fails for `a = -3 c²` and `Z = 1`, where
`L = 3 X² - 3 c²`, if `r² = 3` in the field: five multiplications are enough. -/
theorem five_products_of_fixed_a {R : Type*} [CommRing R] [Algebra K R] {r c : K} (hr : r ^ 2 = 3)
    (x n l : R) (hl : l = 3 * x ^ 2 - 3 * algebraMap K R c ^ 2) :
    ∃ W, Reach (Submodule.span K {1, x, n, l}) 5 W ∧
      dblX x n l ∈ W ∧ dblN x n l ∈ W ∧ dblL x n l ∈ W := by
  have new : ∀ (V : Submodule K R) (w : R), w ∈ V ⊔ Submodule.span K {w} := fun V w =>
    mem_step.2 ⟨1, 0, V.zero_mem, by simp⟩
  have old : ∀ {V : Submodule K R} {w v : R}, v ∈ V → v ∈ V ⊔ Submodule.span K {w} := fun h =>
    Submodule.mem_sup_left h
  have nat : ∀ {V : Submodule K R} (c : ℕ) {v : R}, v ∈ V → (c : R) * v ∈ V := fun c v h => by
    simpa using intCast_mul_mem (c : ℤ) h
  set V₀ : Submodule K R := Submodule.span K {1, x, n, l}
  have h1 : (1 : R) ∈ V₀ := Submodule.subset_span (by simp)
  have hx : x ∈ V₀ := Submodule.subset_span (by simp)
  have hn : n ∈ V₀ := Submodule.subset_span (by simp)
  have hl₀ : l ∈ V₀ := Submodule.subset_span (by simp)
  -- `T = L X`, `g = N²`, `X' = X (3 T - 2 g) + a L`, `u = r (T - a X)`,
  -- `N' = (g - 3 T - u) (g - 3 T + u) + 3 a² L - a³`, `L' = 3 (X' - c g) (X' + c g)`
  have s₁ := (Reach.base (V₀ := V₀)).step hl₀ hx
  have s₂ := s₁.step (old hn) (old hn)
  have hT := old (w := n * n) (new V₀ (l * x))
  have hg := new (V₀ ⊔ Submodule.span K {l * x}) (n * n)
  have s₃ := s₂.step (old (old hx)) (Submodule.sub_mem _ (nat 3 hT) (nat 2 hg))
  have hd := Submodule.sub_mem _ hg (nat 3 hT)
  have hu := Submodule.smul_mem _ r
    (Submodule.add_mem _ hT (Submodule.smul_mem _ (3 * c ^ 2) (old (old hx))))
  have s₄ := s₃.step (old (Submodule.sub_mem _ hd hu)) (old (Submodule.add_mem _ hd hu))
  have hX := Submodule.sub_mem _ (new _ (x * (((3 : ℕ) : R) * (l * x) - ((2 : ℕ) : R) * (n * n))))
    (Submodule.smul_mem _ (3 * c ^ 2) (old (old (w := n * n) (old (w := l * x) hl₀))))
  have hcg := Submodule.smul_mem _ c hg
  have s₅ := s₄.step (old (Submodule.sub_mem _ hX (old hcg))) (old (Submodule.add_mem _ hX (old hcg)))
  have hr' : algebraMap K R r ^ 2 = 3 := by rw [← map_pow, hr, map_ofNat]
  refine ⟨_, s₅, ?_, ?_, ?_⟩
  · convert old (old hX) using 1
    simp only [dblX, Algebra.smul_def, map_mul, map_pow, map_ofNat]
    rw [hl]; push_cast; ring
  · convert old (Submodule.add_mem _ (new _ _) (old (old (old (old (Submodule.add_mem _
      (Submodule.smul_mem _ (27 * c ^ 4) hl₀) (Submodule.smul_mem _ (27 * c ^ 6) h1))))))) using 1
    simp only [dblN, Algebra.smul_def, map_mul, map_pow, map_ofNat]
    rw [hl]; push_cast
    linear_combination 9 * x ^ 6 * hr'
  · convert nat 3 (new _ _) using 1
    simp only [dblL, dblN, Algebra.smul_def, map_mul, map_pow, map_ofNat]
    rw [hl]; push_cast; ring

/-- STATUS: The identities behind a doubling in one division and four multiplications (counted by
reading: `L / N`, `s²`, `s d`, `d²`, `s n'`), at the scale `u = 1 / N`, where `Z' = -Z`. -/
theorem five_operations_with_division (x n l : K) (hn : n ≠ 0) :
    let s := l / n
    let x' := s ^ 2 - 2 * x
    let d := x' - x
    let n' := 2 * (s * d) + n
    let l' := d ^ 2 + s * n'
    x' * n ^ 2 = dblX x n l ∧ n' * n ^ 3 = dblN x n l ∧ l' * n ^ 4 = dblL x n l := by
  simp only [dblX, dblN, dblL]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end NistP.LowerBound
