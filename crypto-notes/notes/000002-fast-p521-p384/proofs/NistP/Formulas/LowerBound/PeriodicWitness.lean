import NistP.Formulas.LowerBound.NoQuadratic
import NistP.Formulas.LowerBound.CurveDouble
import NistP.Spec.Curve

/-!
# Periodic programs that exist

Five values a doubling on every curve (the program of the note with six reductions, without `Z'`, in characteristic not 3,
and the doubling of `x` alone with its scale), four on a curve with a rational point of order two, or with `a = 0` over a
field with a square root of `-3`, and the facts on P-384 and P-521 that the bounds ask for.
-/
namespace NistP.LowerBound

open Polynomial

section Build
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (σ : F →ₐ[k] F) {ι : Type*}

/-- The values of later periods from those of the first, for `D = 4`. -/
def later (w : ι → ℕ) (ψ : F) (φ : ι → F) (i : ι) : ℕ → F
  | 0 => φ i
  | r + 1 => σ (later w ψ φ i r) * ψ ^ (w i * 4 ^ r)

/-- The run with the first values `φ` and the scale `Z' = ψ Z⁴`. -/
def Run.ofFirst (w : ι → ℕ) (ψ : F) (φ : ι → F) (hw : ∀ i, 0 < w i) (hψ : ψ ≠ 0) (hφ : ∀ i, φ i ≠ 0) : Run σ ι where
  D := 4
  w := w
  ψ := ψ
  val j := later σ w ψ φ j.1 j.2
  two_le := by norm_num
  w_pos := hw
  val_ne := fun ⟨i, r⟩ => by
    induction r with
    | zero => exact hφ i
    | succ r ih => exact mul_ne_zero ((map_ne_zero σ).2 ih) (pow_ne_zero _ hψ)
  next _ _ := rfl

variable {σ}

theorem Run.mem_products (R : Run σ ι) {d : ℕ} {f : F} (c c' : k) (j l j' l' : ι × ℕ) (h : R.wt j + R.wt l = d)
    (h' : R.wt j' + R.wt l' = d)
    (e : f = algebraMap k F c * (R.val j * R.val l) + algebraMap k F c' * (R.val j' * R.val l')) : f ∈ R.products d := by
  rw [e, ← Algebra.smul_def, ← Algebra.smul_def]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, l, h, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', l', h', rfl⟩))

theorem Run.mem_products3 (R : Run σ ι) {d : ℕ} {f : F} (c c' c'' : k) (j l j' l' j'' l'' : ι × ℕ) (h : R.wt j + R.wt l = d)
    (h' : R.wt j' + R.wt l' = d) (h'' : R.wt j'' + R.wt l'' = d)
    (e : f = algebraMap k F c * (R.val j * R.val l) + algebraMap k F c' * (R.val j' * R.val l') + algebraMap k F c'' * (R.val j'' * R.val l'')) : f ∈ R.products d := by
  rw [e, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, l, h, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', l', h', rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j'', l'', h'', rfl⟩))

theorem Run.mem_level (R : Run σ ι) {d : ℕ} {f : F} (c : k) (j : ι × ℕ) (h : R.wt j = d)
    (e : f = algebraMap k F c * R.val j) : f ∈ R.level d := by
  rw [e, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h, rfl⟩)

end Build

variable {k : Type*} [Field k] {a b : k}

theorem transcendental_quotient (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {c : k} (hc : c ≠ 0) :
    Transcendental k ((algebraMap k _ c * ratY a b) ^ 2 / ratX a b ^ 3) := by
  have x0 : ratX a b ≠ 0 := by simpa using aeval_ratX_ne_zero (a := a) (b := b) X_ne_zero
  have ht : Transcendental k (ratX a b)⁻¹ := fun h => transcendental_ratX (IsAlgebraic.inv_iff.1 h)
  have hp : (C (c ^ 2) * X ^ 0 + C (c ^ 2 * a) * X ^ 2 + C (c ^ 2 * b) * X ^ 3 : k[X]).natDegree ≠ 0 := fun h => by
    have e := eq_C_of_natDegree_eq_zero h
    have e₂ := congrArg (fun f => f.coeff 2) e
    have e₃ := congrArg (fun f => f.coeff 3) e
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C] at e₂ e₃
    have ha : a = 0 := by simpa [hc] using e₂
    have hb : b = 0 := by simpa [hc] using e₃
    exact hD (by simp [ha, hb])
  have := ht.aeval _ hp (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 fun h => hp (by rw [h, natDegree_zero])))
  convert this using 1
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, mul_pow, ratY_sq, ← algebraMap_ratFn]
  field_simp

variable [DecidableEq (RatFn a b)] {σ : RatFn a b →ₐ[k] RatFn a b}

/-- STATUS: On every elliptic curve in characteristic not 2 or 3 there is a run with five values a doubling and `Z' = -N Z`,
with the x-coordinate among its values, which give it without `Z` if `a b ≠ 0`: `X, N, L`, `g = N²` and `D = L² - 3 g X`, with `X' = L² - 2 g X`,
`N' = 2 L D + g²`, `L' = D² + L N'`. -/
theorem exists_run_five (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hσ : IsDoubling σ) :
    ∃ R : Run σ (Fin 5), R.Computes ∧ R.Moves ∧ ratX a b ∈ R.level 2 ∧ R.ψ ∈ R.level (R.D - 1) ∧
      (a ≠ 0 → b ≠ 0 → R.Determines (ratX a b)) := by
  set x := ratX a b with hx
  set y := ratY a b with hy
  have x0 : x ≠ 0 := by simpa using aeval_ratX_ne_zero (a := a) (b := b) X_ne_zero
  have y0 : 2 * y ≠ 0 := mul_ne_zero (two_ne_zero_ratFn h2) ratY_ne_zero
  have l0 : 3 * x ^ 2 + cst a b a ≠ 0 := by
    have := aeval_ratX_ne_zero (a := a) (b := b) (p := C 3 * X ^ 2 + C a * X ^ 0) fun h => h3 (by
      simpa only [coeff_add, coeff_C_mul_X_pow, coeff_zero, if_true, OfNat.ofNat_ne_zero, if_false, add_zero]
        using congrArg (fun f => f.coeff 2) h)
    simpa [map_ofNat, algebraMap_ratFn] using this
  have d0 : (3 * x ^ 2 + cst a b a) ^ 2 - 3 * ((2 * y) ^ 2 * x) ≠ 0 := by
    have := aeval_ratX_ne_zero (a := a) (b := b)
      (p := C (-3) * X ^ 4 + C (-6 * a) * X ^ 2 + C (-12 * b) * X ^ 1 + C (a ^ 2) * X ^ 0) fun h => h3 (by
        have e := congrArg (fun f => f.coeff 4) h
        simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at e
        simpa using e)
    convert this using 1
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, aeval_C, aeval_X, algebraMap_ratFn a, algebraMap_ratFn b]
    linear_combination (-12 * x) * ratY_sq (a := a) (b := b)
  have eX := hσ.x_mul h2
  have eY := hσ.y_mul h2
  rw [← hx, ← hy] at eX eY
  have ec : σ (cst a b a) = cst a b a := by rw [← algebraMap_ratFn, σ.commutes]
  let R : Run σ (Fin 5) := .ofFirst σ ![2, 3, 4, 6, 8] (-(2 * y))
    ![x, 2 * y, 3 * x ^ 2 + cst a b a, (2 * y) ^ 2, (3 * x ^ 2 + cst a b a) ^ 2 - 3 * ((2 * y) ^ 2 * x)]
    (fun i => by fin_cases i <;> simp) (neg_ne_zero.2 y0)
    (fun i => by fin_cases i; exacts [x0, y0, l0, pow_ne_zero 2 y0, d0])
  refine ⟨R, fun i => ?_, ⟨(1, 0), (0, 0), ?_⟩, R.mem_level 1 (0, 0) rfl ?_, R.mem_level (-1) (1, 0) rfl ?_,
    fun ha hb => ?_⟩
  · fin_cases i
    · refine ⟨1, R.mem_products 1 (-2) (2, 0) (2, 0) (3, 0) (0, 0) rfl rfl ?_⟩
      change σ x * (-(2 * y)) ^ 2 = _ * ((3 * x ^ 2 + cst a b a) * (3 * x ^ 2 + cst a b a)) + _ * ((2 * y) ^ 2 * x)
      simp only [map_one, map_neg, map_ofNat]
      linear_combination eX
    · refine ⟨1, R.mem_products 2 1 (2, 0) (4, 0) (3, 0) (3, 0) rfl rfl ?_⟩
      change σ (2 * y) * (-(2 * y)) ^ 3 = _ * ((3 * x ^ 2 + cst a b a)
        * ((3 * x ^ 2 + cst a b a) ^ 2 - 3 * ((2 * y) ^ 2 * x))) + _ * ((2 * y) ^ 2 * (2 * y) ^ 2)
      simp only [map_one, map_mul, map_ofNat]
      linear_combination (-2 * (2 * y) ^ 2) * eY + 2 * (3 * x ^ 2 + cst a b a) * eX
    · refine ⟨1, R.mem_products 1 1 (4, 0) (4, 0) (2, 0) (1, 1) rfl rfl ?_⟩
      change σ (3 * x ^ 2 + cst a b a) * (-(2 * y)) ^ 4
        = _ * (((3 * x ^ 2 + cst a b a) ^ 2 - 3 * ((2 * y) ^ 2 * x)) * ((3 * x ^ 2 + cst a b a) ^ 2 - 3 * ((2 * y) ^ 2 * x)))
          + _ * ((3 * x ^ 2 + cst a b a) * (σ (2 * y) * (-(2 * y)) ^ 3))
      simp only [map_one, map_add, map_mul, map_pow, map_ofNat, ec]
      linear_combination (2 * (2 * y) ^ 2 * (3 * x ^ 2 + cst a b a)) * eY
        + (3 * (σ x * (2 * y) ^ 2 + ((3 * x ^ 2 + cst a b a) ^ 2 - 2 * (2 * y) ^ 2 * x))
          - 2 * (3 * x ^ 2 + cst a b a) ^ 2) * eX
    · refine ⟨0, R.mem_products 1 0 (1, 0) (1, 0) (1, 0) (1, 0) rfl rfl ?_⟩
      change (2 * y) ^ 2 = _ * (2 * y * (2 * y)) + _ * (2 * y * (2 * y))
      simp only [map_one, map_zero]
      ring
    · refine ⟨0, R.mem_products 1 (-3) (2, 0) (2, 0) (3, 0) (0, 0) rfl rfl ?_⟩
      change (3 * x ^ 2 + cst a b a) ^ 2 - 3 * ((2 * y) ^ 2 * x)
        = _ * ((3 * x ^ 2 + cst a b a) * (3 * x ^ 2 + cst a b a)) + _ * ((2 * y) ^ 2 * x)
      simp only [map_one, map_neg, map_ofNat]
      ring
  · have := transcendental_quotient hD h2
    rw [map_ofNat] at this
    exact this
  · rw [map_one, one_mul]; rfl
  · rw [map_neg, map_one, neg_one_mul]; rfl
  · have nn : 2 * y * (2 * y) ∈ R.forms 6 := Submodule.subset_span ⟨{(1, 0), (1, 0)}, rfl, by simp; rfl⟩
    have xl : x * (3 * x ^ 2 + cst a b a) ∈ R.forms 6 := Submodule.subset_span ⟨{(0, 0), (2, 0)}, rfl, by simp; rfl⟩
    have xx : x * (x * x) ∈ R.forms 6 := Submodule.subset_span ⟨{(0, 0), (0, 0), (0, 0)}, rfl, by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton]; rfl⟩
    have e : a • (2 * y * (2 * y) - (4 : k) • (x * (3 * x ^ 2 + cst a b a)) + (8 : k) • (x * (x * x)))
        = algebraMap k _ (2 * 2 * a * b) := by
      simp only [Algebra.smul_def, map_mul, map_ofNat, algebraMap_ratFn a, algebraMap_ratFn b]
      linear_combination (4 * cst a b a) * ratY_sq (a := a) (b := b)
    refine ⟨6, (4 * b) • (x * (3 * x ^ 2 + cst a b a) - (3 : k) • (x * (x * x))),
      Submodule.smul_mem _ _ (sub_mem xl (Submodule.smul_mem _ _ xx)), _,
      Submodule.smul_mem _ a (add_mem (sub_mem nn (Submodule.smul_mem _ 4 xl)) (Submodule.smul_mem _ 8 xx)),
      e ▸ (_root_.map_ne_zero _).2 (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) ha) hb), ?_⟩
    rw [e]
    simp only [Algebra.smul_def, map_mul, map_ofNat, algebraMap_ratFn a, algebraMap_ratFn b]
    ring

/-- STATUS: There is a run with four values a doubling on `y² = x³ + b` if `ρ² = -3`: `X, Y`, `B = X²`, `c = Y² + ν X B`, with
`X' = 3 ρ B² - 8 c X`, `Y' = s X' B - 8 c²` and `Z' = 2 Y Z`. -/
theorem exists_run_four (h2 : (2 : k) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (ha : a = 0) {ρ : k} (hρ : ρ ^ 2 = -3)
    (hσ : IsDoubling σ) :
    ∃ R : Run σ (Fin 4), R.Computes ∧ R.Moves ∧ ratX a b ∈ R.level 2 ∧ R.ψ ∈ R.level (R.D - 1) := by
  have hb : b ≠ 0 := fun hb => hD (by simp [ha, hb])
  have h8 : (8 : k) ≠ 0 := by
    rw [show (8 : k) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  obtain ⟨ν, hν⟩ : ∃ ν : k, 8 * ν = 3 * ρ - 9 := ⟨(3 * ρ - 9) / 8, mul_div_cancel₀ _ h8⟩
  obtain ⟨s, hs⟩ : ∃ s : k, s = -(9 + 4 * ν) / 2 := ⟨_, rfl⟩
  have hs' : 2 * s = -(9 + 4 * ν) := by rw [hs]; exact mul_div_cancel₀ _ h2
  have hq : 8 * ν ^ 2 - 9 * s - 27 = 0 := mul_left_cancel₀ h8 (by
    linear_combination (8 * ν + 3 * ρ + 9) * hν - 36 * hs' + 9 * hρ)
  have eν := congrArg (algebraMap k (RatFn a b)) hν
  have es := congrArg (algebraMap k (RatFn a b)) hs'
  have eq := congrArg (algebraMap k (RatFn a b)) hq
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at eν es eq
  set x := ratX a b with hx
  set y := ratY a b with hy
  have ea : cst a b a = 0 := by rw [← algebraMap_ratFn, map_eq_zero]; exact ha
  have x0 : x ≠ 0 := by simpa using aeval_ratX_ne_zero (a := a) (b := b) X_ne_zero
  have y0 : y ≠ 0 := ratY_ne_zero
  have c0 : y ^ 2 + algebraMap k _ ν * (x ^ 2 * x) ≠ 0 := by
    have := aeval_ratX_ne_zero (a := a) (b := b) (p := C (1 + ν) * X ^ 3 + C b * X ^ 0) fun h => hb (by
      have e := congrArg (fun f => f.coeff 0) h
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at e
      simpa using e)
    convert this using 1
    simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X, algebraMap_ratFn b]
    linear_combination ratY_sq (a := a) (b := b) + x * ea
  have eX := hσ.x_mul h2
  have eY := hσ.y_mul h2
  rw [← hx, ← hy, ea] at eX eY
  let R : Run σ (Fin 4) := .ofFirst σ ![2, 3, 4, 6] (2 * y) ![x, y, x ^ 2, y ^ 2 + algebraMap k _ ν * (x ^ 2 * x)]
    (fun i => by fin_cases i <;> simp) (mul_ne_zero (two_ne_zero_ratFn h2) y0)
    (fun i => by fin_cases i; exacts [x0, y0, pow_ne_zero 2 x0, c0])
  refine ⟨R, fun i => ?_, ⟨(1, 0), (0, 0), ?_⟩, R.mem_level 1 (0, 0) rfl ?_, R.mem_level 2 (1, 0) rfl ?_⟩
  · fin_cases i
    · refine ⟨1, R.mem_products (3 * ρ) (-8) (2, 0) (2, 0) (3, 0) (0, 0) rfl rfl ?_⟩
      change σ x * (2 * y) ^ 2 = _ * (x ^ 2 * x ^ 2) + _ * ((y ^ 2 + algebraMap k _ ν * (x ^ 2 * x)) * x)
      simp only [map_mul, map_neg, map_ofNat]
      linear_combination eX + x ^ 4 * eν
    · refine ⟨1, R.mem_products s (-8) (0, 1) (2, 0) (3, 0) (3, 0) rfl rfl ?_⟩
      change σ y * (2 * y) ^ 3 = _ * (σ x * (2 * y) ^ 2 * x ^ 2)
        + _ * ((y ^ 2 + algebraMap k _ ν * (x ^ 2 * x)) * (y ^ 2 + algebraMap k _ ν * (x ^ 2 * x)))
      simp only [map_neg, map_ofNat]
      linear_combination (2 * y) ^ 2 * eY - (3 + algebraMap k _ s) * x ^ 2 * eX + 4 * x ^ 3 * y ^ 2 * es + x ^ 6 * eq
    · refine ⟨0, R.mem_products 1 0 (0, 0) (0, 0) (0, 0) (0, 0) rfl rfl ?_⟩
      change x ^ 2 = _ * (x * x) + _ * (x * x)
      simp only [map_one, map_zero]
      ring
    · refine ⟨0, R.mem_products 1 ν (1, 0) (1, 0) (2, 0) (0, 0) rfl rfl ?_⟩
      change y ^ 2 + algebraMap k _ ν * (x ^ 2 * x) = _ * (y * y) + _ * (x ^ 2 * x)
      simp only [map_one]
      ring
  · have := transcendental_quotient hD (one_ne_zero (α := k))
    rw [map_one, one_mul] at this
    exact this
  · rw [map_one, one_mul]; rfl
  · rw [map_ofNat]; rfl

theorem IsDoublingX.x_mul (h2 : (2 : k) ≠ 0) (hσ : IsDoublingX σ) :
    σ (ratX a b) * (2 * ratY a b) ^ 2 = (3 * ratX a b ^ 2 + cst a b a) ^ 2 - 2 * (2 * ratY a b) ^ 2 * ratX a b := by
  obtain ⟨τ, hτ⟩ := exists_isDoubling (a := a) (b := b) h2
  obtain ⟨G, η, hG, h⟩ := hσ
  obtain ⟨G', hG', h'⟩ := id hτ
  obtain rfl := hG.point_eq hG'
  rw [(h.unique h').1]
  exact hτ.x_mul h2

/-- STATUS: On every curve in characteristic not 2 the doubling of `x` alone is a run with five values, the scale among them:
`Z`, `X = x Z`, `S = X² - a Z²`, `B = Z²`, `C = X Z`, with `X' = S² - 8 b C B` and `Z' = 4 C S + 8 a C B + 4 b B²`. -/
theorem exists_run_five_x (h2 : (2 : k) ≠ 0) (hσ : IsDoublingX σ) :
    ∃ R : Run σ (Fin 5), R.Computes ∧ ratX a b ∈ R.level 2 ∧ R.Determines (ratX a b) ∧
      R.w 0 = 1 ∧ R.val (0, 0) = 1 ∧ R.val (0, 1) = R.ψ := by
  set x := ratX a b with hx
  set y := ratY a b with hy
  set A := algebraMap k (RatFn a b) a with hA
  set B := algebraMap k (RatFn a b) b with hB
  have hAc : cst a b a = A := (algebraMap_ratFn a).symm
  have hBc : cst a b b = B := (algebraMap_ratFn b).symm
  have hyq : y ^ 2 = x ^ 3 + A * x + B := by rw [hy, ratY_sq, hAc, hBc]
  have y0 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (two_ne_zero_ratFn h2) ratY_ne_zero)
  have x0 : x ≠ 0 := ratX_ne_zero
  have s0 : x ^ 2 - A ≠ 0 := fun h => transcendental_ratX (a := a) (b := b) (by
    have : IsAlgebraic k (x ^ 2) := by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a
    exact this.of_pow two_pos)
  have eX := hσ.x_mul h2
  rw [← hx, ← hy, hAc] at eX
  let R : Run σ (Fin 5) := .ofFirst σ ![1, 1, 2, 2, 2] ((2 * y) ^ 2) ![1, x, x ^ 2 - A, 1, x]
    (fun i => by fin_cases i <;> simp) y0 (fun i => by fin_cases i; exacts [one_ne_zero, x0, s0, one_ne_zero, x0])
  refine ⟨R, fun i => ?_, R.mem_level 1 (4, 0) rfl (by rw [map_one, one_mul]; rfl), ?_, rfl, rfl, ?_⟩
  · fin_cases i
    · refine ⟨1, R.mem_products3 4 (8 * a) (4 * b) (4, 0) (2, 0) (4, 0) (3, 0) (3, 0) (3, 0) rfl rfl rfl ?_⟩
      change σ 1 * ((2 * y) ^ 2) ^ 1 = _ * (x * (x ^ 2 - A)) + _ * (x * 1) + _ * (1 * 1)
      simp only [map_one, map_mul, map_ofNat, ← hA, ← hB]
      linear_combination 4 * hyq
    · refine ⟨1, R.mem_products 1 (-8 * b) (2, 0) (2, 0) (4, 0) (3, 0) rfl rfl ?_⟩
      change σ x * ((2 * y) ^ 2) ^ 1 = _ * ((x ^ 2 - A) * (x ^ 2 - A)) + _ * (x * 1)
      simp only [map_one, map_mul, map_neg, map_ofNat, ← hB]
      linear_combination eX - 8 * x * hyq
    · refine ⟨0, R.mem_products 1 (-a) (1, 0) (1, 0) (0, 0) (0, 0) rfl rfl ?_⟩
      change x ^ 2 - A = _ * (x * x) + _ * (1 * 1)
      simp only [map_one, map_neg, ← hA]
      ring
    · refine ⟨0, R.mem_products 1 0 (0, 0) (0, 0) (0, 0) (0, 0) rfl rfl ?_⟩
      change (1 : RatFn a b) = _ * (1 * 1) + _ * (1 * 1)
      simp
    · refine ⟨0, R.mem_products 1 0 (1, 0) (0, 0) (1, 0) (0, 0) rfl rfl ?_⟩
      change x = _ * (x * 1) + _ * (x * 1)
      simp
  · have m1 : x ∈ R.forms 1 := Submodule.subset_span ⟨{(1, 0)}, rfl, by simp; rfl⟩
    have m0 : (1 : RatFn a b) ∈ R.forms 1 := Submodule.subset_span ⟨{(0, 0)}, rfl, by simp; rfl⟩
    exact ⟨1, x, m1, 1, m0, one_ne_zero, mul_one x⟩
  · change σ 1 * ((2 * y) ^ 2) ^ 1 = (2 * y) ^ 2
    simp

/-- STATUS: With a root `e` of the cubic, the doubling of `x` alone is a run with four values: `W = Z²`, `T = (x - e) Z²`,
`U = W T`, `V = T² + 3 e W T + (3 e² + a) W²`, with `W' = 4 U V` and `T' = V² - 6 e U V - (3 e² + 4 a) U²`. -/
theorem exists_run_four_of_root (h2 : (2 : k) ≠ 0) {e : k} (he : e ^ 3 + a * e + b = 0) (hσ : IsDoublingX σ) :
    ∃ R : Run σ (Fin 4), R.Computes ∧ R.Moves ∧ ratX a b ∈ R.level 2 ∧ R.Determines (ratX a b) := by
  set x := ratX a b with hx
  set y := ratY a b with hy
  set E := algebraMap k (RatFn a b) e with hEdef
  set A := algebraMap k (RatFn a b) a with hA
  have hE : E ^ 3 + A * E + cst a b b = 0 := by
    have := congrArg (algebraMap k (RatFn a b)) he
    simpa only [map_add, map_mul, map_pow, map_zero, algebraMap_ratFn b] using this
  have hAc : cst a b a = A := (algebraMap_ratFn a).symm
  have hyq : y ^ 2 = (x - E) * (x ^ 2 + E * x + E ^ 2 + A) := by
    rw [hy, ratY_sq, hAc]; linear_combination hE
  have tq := mul_ne_zero_iff.1 (hyq ▸ pow_ne_zero 2 (ratY_ne_zero (a := a) (b := b)))
  have y0 : 2 * y ≠ 0 := mul_ne_zero (two_ne_zero_ratFn h2) ratY_ne_zero
  have eX := hσ.x_mul h2
  rw [← hx, ← hy, hAc] at eX
  have σE : σ E = E := σ.commutes e
  let R : Run σ (Fin 4) := .ofFirst σ ![2, 2, 4, 4] (2 * y) ![1, x - E, x - E, x ^ 2 + E * x + E ^ 2 + A]
    (fun i => by fin_cases i <;> simp) y0 (fun i => by fin_cases i; exacts [one_ne_zero, tq.1, tq.1, tq.2])
  refine ⟨R, fun i => ?_, ⟨(1, 0), (0, 0), ?_⟩, ?_, ?_⟩
  · fin_cases i
    · refine ⟨1, R.mem_products 4 0 (2, 0) (3, 0) (2, 0) (3, 0) rfl rfl ?_⟩
      change σ 1 * (2 * y) ^ 2 = _ * ((x - E) * (x ^ 2 + E * x + E ^ 2 + A)) + _ * ((x - E) * (x ^ 2 + E * x + E ^ 2 + A))
      simp only [map_one, map_zero, map_ofNat]
      linear_combination 4 * hyq
    · refine ⟨1, R.mem_products3 1 (-6 * e) (-(3 * e ^ 2 + 4 * a)) (3, 0) (3, 0) (3, 0) (2, 0) (2, 0) (2, 0) rfl rfl rfl ?_⟩
      change σ (x - E) * (2 * y) ^ 2 = _ * ((x ^ 2 + E * x + E ^ 2 + A) * (x ^ 2 + E * x + E ^ 2 + A))
        + _ * ((x ^ 2 + E * x + E ^ 2 + A) * (x - E)) + _ * ((x - E) * (x - E))
      simp only [map_one, map_sub, map_mul, map_neg, map_add, map_pow, map_ofNat, σE, ← hEdef, ← hA]
      linear_combination eX - (8 * x + 4 * E) * hyq
    · refine ⟨0, R.mem_products 1 0 (0, 0) (1, 0) (0, 0) (1, 0) rfl rfl ?_⟩
      change x - E = _ * (1 * (x - E)) + _ * (1 * (x - E))
      simp
    · refine ⟨0, R.mem_products3 1 (3 * e) (3 * e ^ 2 + a) (1, 0) (1, 0) (0, 0) (1, 0) (0, 0) (0, 0) rfl rfl rfl ?_⟩
      change x ^ 2 + E * x + E ^ 2 + A = _ * ((x - E) * (x - E)) + _ * (1 * (x - E)) + _ * (1 * 1)
      simp only [map_one, map_mul, map_add, map_pow, map_ofNat, ← hEdef, ← hA]
      ring
  · change Transcendental k ((x - E) ^ 2 / 1 ^ 2)
    intro h
    have h1 : IsAlgebraic k (x - E) := by
      rw [one_pow, div_one] at h
      exact h.of_pow two_pos
    have h2' : IsAlgebraic k (x - E + E) := h1.add (isAlgebraic_algebraMap e)
    rw [sub_add_cancel] at h2'
    exact transcendental_ratX h2'
  · have : x = (x - E) + E * 1 := by ring
    rw [this]
    exact add_mem (R.mem_level 1 (1, 0) rfl (by rw [map_one, one_mul]; rfl)) (R.mem_level e (0, 0) rfl rfl)
  · have m1 : x - E ∈ R.forms 2 := Submodule.subset_span ⟨{(1, 0)}, rfl, by simp; rfl⟩
    have m0 : (1 : RatFn a b) ∈ R.forms 2 := Submodule.subset_span ⟨{(0, 0)}, rfl, by simp; rfl⟩
    refine ⟨2, _, add_mem m1 (Submodule.smul_mem _ e m0), 1, m0, one_ne_zero, ?_⟩
    rw [Algebra.smul_def]; ring

end NistP.LowerBound

namespace NistP.Curve
variable (C : Curve)

theorem cast_ne_zero_of_lt {m : ℕ} (h0 : 0 < m) (h : m < 4) : (m : C.F) ≠ 0 := fun e => by
  have h₁ := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 e)
  have h₂ := C.p_lower
  have h₃ : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)
  omega

/-- A curve of odd prime order meets the premises of the bounds on periodic programs: the characteristic is not 2 or 3,
`a`, `b` and the discriminant are not zero, and the cubic has no root in the field. -/
theorem periodic_premises : (2 : C.F) ≠ 0 ∧ (3 : C.F) ≠ 0 ∧ (-3 : C.F) ≠ 0 ∧ (C.b : C.F) ≠ 0 ∧
    4 * (-3 : C.F) ^ 3 + 27 * (C.b : C.F) ^ 2 ≠ 0 ∧ ∀ e : C.F, e ^ 3 + -3 * e + C.b ≠ 0 := by
  have h2 : (2 : C.F) ≠ 0 := by exact_mod_cast C.cast_ne_zero_of_lt (m := 2) (by norm_num) (by norm_num)
  have h3 : (3 : C.F) ≠ 0 := by exact_mod_cast C.cast_ne_zero_of_lt (m := 3) (by norm_num) (by norm_num)
  have hroot : ∀ e : C.F, e ^ 3 + -3 * e + C.b ≠ 0 := fun e he => by
    have hn : (short (-3 : C.F) C.b).Nonsingular e 0 := by
      rw [WeierstrassCurve.Affine.nonsingular_iff', short_equation_iff]
      refine ⟨by linear_combination -he, .inl fun h0 => C.disc_ne ?_⟩
      simp only [short] at h0
      linear_combination (54 * e + 27 * C.b) * he - (-18 * e ^ 2 - 9 * C.b * e + 36) * h0
    have hP : IsAff (.some e 0 hn : C.Point) e 0 := ⟨hn, rfl⟩
    have hd : addOrderOf (.some e 0 hn : C.Point) ∣ 2 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [two_nsmul]; exact hP.add_self_eq_zero_iff.2 (by simp))
    rw [C.addOrderOf_eq hP.ne_zero] at hd
    have h₁ := Nat.le_of_dvd (by norm_num) hd
    have h₂ := C.n_lower
    have h₃ : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)
    omega
  exact ⟨h2, h3, neg_ne_zero.2 h3, by simpa using hroot 0, C.disc_ne, hroot⟩

end NistP.Curve

/-- The traces of P-384 and P-521 are not zero, and `4 p - t²` is 1 modulo 3, so not three times a square. -/
theorem NistP.trace_facts : ∀ C ∈ [NistP.params384, NistP.params521],
    C.p + 1 ≠ C.n ∧ (4 * (C.p : ℤ) - (C.p + 1 - C.n) ^ 2) % 3 = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide +kernel
