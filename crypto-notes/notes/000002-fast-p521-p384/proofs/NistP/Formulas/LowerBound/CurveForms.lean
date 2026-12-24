import NistP.Formulas.LowerBound.Levels
import NistP.Formulas.LowerBound.Graded
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Functions on one curve: the comparisons behind the bound for one curve

On `y² = x³ + a x + b` with `a b ≠ 0` put `n = 2 y`, `l = 3 x² + a` and `f = n²`. The values `X', N', L'` of the double are the
polynomials `φ, ν, λ` in `x`. The lemmas of this file compare coefficients of `xⁱ` and `xⁱ n`; the result is in
`NistP.Formulas.LowerBound.FixedCurve`.
-/
namespace NistP.LowerBound

open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {a b : K}

/-- The function `n = 2 y`. -/
noncomputable def fnN (a b : K) : Fn a b := 2 * fnY a b
/-- The function `l = 3 x² + a`. -/
noncomputable def fnL (a b : K) : Fn a b := 3 * fnX a b ^ 2 + algebraMap K _ a

local notation "ι" => algebraMap K (Fn a b)
local notation "x" => fnX a b
local notation "n" => fnN a b
local notation "l" => fnL a b

/-- `n²` as a polynomial in `x`. -/
noncomputable def fnF (a b : K) : Fn a b := 4 * (fnX a b ^ 3 + algebraMap K _ a * fnX a b + algebraMap K _ b)
/-- `X'` as a polynomial in `x`. -/
noncomputable def dX (a b : K) : K[X] := X ^ 4 - C (2 * a) * X ^ 2 - C (8 * b) * X + C (a ^ 2)
/-- `N'` as a polynomial in `x`. -/
noncomputable def dN (a b : K) : K[X] := C (-2) * X ^ 6 - C (10 * a) * X ^ 4 - C (40 * b) * X ^ 3
  + C (10 * a ^ 2) * X ^ 2 + C (8 * a * b) * X + C (2 * a ^ 3 + 16 * b ^ 2)
/-- `L'` as a polynomial in `x`. -/
noncomputable def dL (a b : K) : K[X] := C 3 * X ^ 8 + C (4 * a) * X ^ 6 - C (48 * b) * X ^ 5 + C (50 * a ^ 2) * X ^ 4
  + C (128 * a * b) * X ^ 3 + C (4 * a ^ 3 + 192 * b ^ 2) * X ^ 2 - C (16 * a ^ 2 * b) * X
  + C (3 * a ^ 4 + 16 * a * b ^ 2)

local notation "f" => fnF a b
local notation "φ" => ofX a b (dX a b)
local notation "ν" => ofX a b (dN a b)
local notation "lam" => ofX a b (dL a b)

theorem ofX_C (c : K) : ofX a b (C c) = ι c := (IsScalarTower.algebraMap_apply K K[X] (Fn a b) c).symm

theorem ofX_X : ofX a b X = x := rfl

local macro "unfold_fn" : tactic => `(tactic|
  simp only [fnL, fnF, dX, dN, dL, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero,
    map_one] at *)

theorem fnN_sq : n ^ 2 = 4 * (x ^ 3 + ι a * x + ι b) := by
  rw [fnN, mul_pow, fnY_sq]; unfold_fn; ring

theorem fnN_sq' : n ^ 2 = f := fnN_sq

theorem dblX_fn : dblX x n l = φ := by
  rw [dblX, fnN_sq]; unfold_fn; ring

theorem dblN_fn : dblN x n l = ν := by
  rw [dblN, show n ^ 4 = (n ^ 2) ^ 2 by ring, fnN_sq]; unfold_fn; ring

theorem dblL_fn : dblL x n l = lam := by
  rw [dblL, dblN_fn, fnN_sq]; unfold_fn; ring

theorem exists_parts (g : Fn a b) : ∃ p q, g = ofX a b p + ofX a b q * fnY a b := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq g
  exact ⟨p, q, by simp [Algebra.smul_def, ofX, fnY]⟩

theorem parts_eq_zero {p q : K[X]} (h : ofX a b p + ofX a b q * fnY a b = 0) : p = 0 ∧ q = 0 :=
  CoordinateRing.smul_basis_eq_zero (by simpa [Algebra.smul_def, ofX, fnY] using h)

theorem ofX_ne_zero {p : K[X]} (h : p ≠ 0) : ofX a b p ≠ 0 := fun h0 => h (parts_eq_zero (q := 0) (by simpa using h0)).1

theorem pole_mul {g g' : Fn a b} (h : g ≠ 0) (h' : g' ≠ 0) : pole (g * g') = pole g + pole g' := by
  rw [pole, map_mul, natDegree_mul (norm_ne_zero h) (norm_ne_zero h'), pole, pole]

theorem pole_algebraMap (c : K) : pole (ι c) = 0 := by rw [← ofX_C, pole_ofX, natDegree_C]

/-- A function with a pole of order at most two is a combination of `1` and `x`. -/
theorem of_pole_le_two {t : Fn a b} (h : pole t ≤ 2) : ∃ p q, t = ι p + ι q * x ∧ (pole t ≤ 1 → q = 0) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq t
  have d := CoordinateRing.degree_norm_smul_basis (W' := short a b) p q
  have h' := degree_le_of_natDegree_le h
  rw [d, max_le_iff] at h'
  obtain rfl : q = 0 := by
    by_contra hq
    have := h'.2
    rw [degree_eq_natDegree hq] at this
    norm_cast at this
  have e : p • (1 : Fn a b) + (0 : K[X]) • CoordinateRing.mk (short a b) Y = ofX a b p := by
    simp [Algebra.smul_def, ofX]
  rw [e, pole_ofX] at h ⊢
  refine ⟨p.coeff 0, p.coeff 1, ?_, fun h1 => coeff_eq_zero_of_natDegree_lt (by omega)⟩
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (show p.natDegree ≤ 1 by omega)]
  unfold_fn; ring

variable (h2 : (2 : K) ≠ 0)
include h2

theorem coeffs (c0 c1 c2 c3 c4 c5 c6 c7 c8 d0 d1 d2 d3 d4 d5 d6 : K)
    (h : ι c0 + ι c1 * x + ι c2 * x ^ 2 + ι c3 * x ^ 3 + ι c4 * x ^ 4 + ι c5 * x ^ 5 + ι c6 * x ^ 6 + ι c7 * x ^ 7
      + ι c8 * x ^ 8 + (ι d0 + ι d1 * x + ι d2 * x ^ 2 + ι d3 * x ^ 3 + ι d4 * x ^ 4 + ι d5 * x ^ 5 + ι d6 * x ^ 6) * n
      = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 ∧ c7 = 0 ∧ c8 = 0 ∧
      d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0 ∧ d5 = 0 ∧ d6 = 0 := by
  obtain ⟨e, o⟩ := parts_eq_zero (a := a) (b := b)
    (p := C c0 + C c1 * X ^ 1 + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5 + C c6 * X ^ 6 + C c7 * X ^ 7
      + C c8 * X ^ 8)
    (q := C 2 * (C d0 + C d1 * X ^ 1 + C d2 * X ^ 2 + C d3 * X ^ 3 + C d4 * X ^ 4 + C d5 * X ^ 5 + C d6 * X ^ 6))
    (by rw [fnN] at h; unfold_fn; linear_combination h)
  replace o := (mul_eq_zero.1 o).resolve_left (C_ne_zero.2 h2)
  have e' := fun i => congrArg (fun p => p.coeff i) e
  have o' := fun i => congrArg (fun p => p.coeff i) o
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_zero] at e' o'
  exact ⟨by simpa using e' 0, by simpa using e' 1, by simpa using e' 2, by simpa using e' 3, by simpa using e' 4,
    by simpa using e' 5, by simpa using e' 6, by simpa using e' 7, by simpa using e' 8, by simpa using o' 0,
    by simpa using o' 1, by simpa using o' 2, by simpa using o' 3, by simpa using o' 4, by simpa using o' 5,
    by simpa using o' 6⟩

theorem fnN_ne_zero : n ≠ 0 := fun h =>
  h2 (C_eq_zero.1 (parts_eq_zero (a := a) (b := b) (p := 0) (q := C 2) (by simpa [fnN, map_ofNat] using h)).2)

theorem pole_fnN : pole n = 3 := by
  have e : n = ι 2 * fnY a b := by rw [fnN, map_ofNat]
  have h := fnN_ne_zero (a := a) (b := b) h2
  rw [e] at h ⊢
  rw [pole_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), pole_algebraMap, pole_fnY]

omit h2 in
theorem natDegree_dX : (dX a b).natDegree = 4 := by rw [dX]; compute_degree!

omit h2 in
theorem dX_ne_zero : φ ≠ 0 := ofX_ne_zero fun h => by simpa [h] using natDegree_dX (a := a) (b := b)

theorem dN_ne_zero : ν ≠ 0 := ofX_ne_zero fun h => by
  have : (dN a b).natDegree = 6 := by rw [dN]; compute_degree!
  simp [h] at this

variable (h3 : (3 : K) ≠ 0)
include h3

omit h2 in
theorem dL_ne_zero : lam ≠ 0 := ofX_ne_zero fun h => by
  have : (dL a b).natDegree = 8 := by rw [dL]; compute_degree!
  simp [h] at this

omit h2 in
theorem pole_fnL : pole l = 4 := by
  have : l = ofX a b (C 3 * X ^ 2 + C a) := by unfold_fn
  rw [this, pole_ofX, show (C 3 * X ^ 2 + C a : K[X]).natDegree = 2 by compute_degree!]

variable (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem cancel (i j k m : ℕ) {v : K} (h : 2 ^ i * 3 ^ j * a ^ k * b ^ m * v = 0) : v = 0 :=
  (mul_eq_zero.1 h).resolve_left (by simp [h2, h3, ha, hb])

theorem phi_ne_low {g s0 s1 s2 s3 s4 s5 : K}
    (e : ι g * φ = ι s0 * x ^ 4 + ι s1 * x ^ 2 + ι s2 + ι s3 * f + ι s4 * x ^ 2 * n + ι s5 * n) : g = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a ^ 2 * g - 4 * b * s3 - s2) (-4 * (a * s3 + 2 * b * g)) (-2 * a * g - s1) (-4 * s3) (g - s0) 0 0 0 0 (-s5) 0
    (-s4) 0 0 0 0
    (by unfold_fn; linear_combination e)
  exact cancel h2 h3 ha hb 3 0 0 1 (by linear_combination -e1 + a * e3)

theorem nu_ne_sq {al c A B D : K} (e : ι al * ν = ι c * (ι A * x * l + ι B * x * n + ι D * f) ^ 2) : al = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (2 * (-8 * D ^ 2 * b ^ 2 * c + a ^ 3 * al + 8 * al * b ^ 2)) (-8 * a * b * (A * D * c + 4 * D ^ 2 * c - al))
    (-A ^ 2 * a ^ 2 * c - 8 * A * D * a ^ 2 * c - 4 * B ^ 2 * b * c - 16 * D ^ 2 * a ^ 2 * c + 10 * a ^ 2 * al)
    (-4 * (6 * A * D * b * c + B ^ 2 * a * c + 8 * D ^ 2 * b * c + 10 * al * b))
    (-2 * a * (3 * A ^ 2 * c + 16 * A * D * c + 16 * D ^ 2 * c + 5 * al)) (-4 * B ^ 2 * c)
    (-9 * A ^ 2 * c - 24 * A * D * c - 16 * D ^ 2 * c - 2 * al) 0 0 0 (-8 * B * D * b * c)
    (-2 * B * a * c * (A + 4 * D)) 0 (-2 * B * c * (3 * A + 4 * D)) 0 0
    (by unfold_fn; linear_combination e - (-ι B ^ 2 * ι c * x ^ 2) * fnN_sq (a := a) (b := b))
  have pq : c * (3 * A + 4 * D) * (A + 4 * D) + 5 * al = 0 := cancel h2 h3 ha hb 1 0 1 0 (by linear_combination -e4)
  have dq : c * D * (A + 4 * D) - al = 0 := cancel h2 h3 ha hb 3 0 1 1 (by linear_combination -e1)
  have dp : c * D * (3 * A + 4 * D) + 5 * al = 0 := cancel h2 h3 ha hb 3 0 0 1 (by linear_combination -e3 + a * e5)
  exact pow_eq_zero_iff two_ne_zero |>.1 (cancel h2 h3 ha hb 0 3 0 0 (by
    linear_combination (5 * al) * pq - c * (3 * A + 4 * D) * (A + 4 * D) * dp - c * D * (A + 4 * D) * e6
      - (2 * al) * dq))

theorem lam_ne_sq {be c A B D : K} (e : ι be * lam = ι c * (ι A * l ^ 2 + ι B * l * n + ι D * f) ^ 2) : be = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    
    (-A ^ 2 * a ^ 4 * c - 8 * A * D * a ^ 2 * b * c - 4 * B ^ 2 * a ^ 2 * b * c - 16 * D ^ 2 * b ^ 2 * c + 3 * a ^ 4 * be + 16 * a * b ^ 2 * be)
    (-4 * a * (2 * A * D * a ^ 2 * c + B ^ 2 * a ^ 2 * c + 8 * D ^ 2 * b * c + 4 * a * b * be))
    (-4 * (3 * A ^ 2 * a ^ 3 * c + 12 * A * D * a * b * c + 6 * B ^ 2 * a * b * c + 4 * D ^ 2 * a ^ 2 * c - a ^ 3 * be - 48 * b ^ 2 * be))
    (-4 * (14 * A * D * a ^ 2 * c + 7 * B ^ 2 * a ^ 2 * c + 8 * D ^ 2 * b * c - 32 * a * b * be))
    (-2 * (27 * A ^ 2 * a ^ 2 * c + 36 * A * D * b * c + 18 * B ^ 2 * b * c + 16 * D ^ 2 * a * c - 25 * a ^ 2 * be))
    (-12 * (10 * A * D * a * c + 5 * B ^ 2 * a * c + 4 * b * be))
    (-4 * (27 * A ^ 2 * a * c + 4 * D ^ 2 * c - a * be)) (-36 * c * (2 * A * D + B ^ 2))
    (-3 * (27 * A ^ 2 * c - be)) (-2 * B * a * c * (A * a ^ 2 + 4 * D * b)) (-8 * B * D * a ^ 2 * c)
    (-6 * B * c * (3 * A * a ^ 2 + 4 * D * b)) (-32 * B * D * a * c) (-54 * A * B * a * c) (-24 * B * D * c)
    (-54 * A * B * c)
    (by unfold_fn; linear_combination e - (-ι B ^ 2 * ι c * (ι a + 3 * x ^ 2) ^ 2) * fnN_sq (a := a) (b := b))
  exact cancel h2 h3 ha hb 4 2 0 1 (by linear_combination -3 * e5 + 5 * a * e7)

theorem nu_ne_cubic {al c4 c5 A B D : K}
    (e : ι al * ν = (ι c4 * l + ι c5 * n) * (ι A * l ^ 2 + ι B * l * n + ι D * f)) : al = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (-A * a ^ 3 * c4 - 4 * B * a * b * c5 - 4 * D * a * b * c4 + 2 * a ^ 3 * al + 16 * al * b ^ 2)
    (-4 * a * (B * a * c5 + D * a * c4 - 2 * al * b))
    (-9 * A * a ^ 2 * c4 - 12 * B * b * c5 - 12 * D * b * c4 + 10 * a ^ 2 * al)
    (-8 * (2 * B * a * c5 + 2 * D * a * c4 + 5 * al * b)) (-a * (27 * A * c4 + 10 * al)) (-12 * (B * c5 + D * c4))
    (-27 * A * c4 - 2 * al) 0 0 (-A * a ^ 2 * c5 - B * a ^ 2 * c4 - 4 * D * b * c5) (-4 * D * a * c5)
    (-6 * a * (A * c5 + B * c4)) (-4 * D * c5) (-9 * (A * c5 + B * c4)) 0 0
    (by unfold_fn; linear_combination e - (-ι B * ι c5 * (ι a + 3 * x ^ 2)) * fnN_sq (a := a) (b := b))
  exact cancel h2 h3 ha hb 3 1 1 1 (by linear_combination 3 * e1 - a ^ 2 * e5)

theorem phi_six {g A2 B2 D2 c2 A B D : K}
    (e : ι g * φ = ι A2 * l ^ 2 + ι B2 * l * n + ι D2 * f + ι c2 * x * (ι A * x * l + ι B * x * n + ι D * f)) :
    c2 * A = 0 ∧ c2 * B = 0 ∧ c2 * D + 2 * g = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (-A2 * a ^ 2 - 4 * D2 * b + a ^ 2 * g) (-4 * (D * b * c2 + D2 * a + 2 * b * g))
    (-a * (A * c2 + 6 * A2 + 4 * D * c2 + 2 * g)) (-4 * D2) (-3 * A * c2 - 9 * A2 - 4 * D * c2 + g) 0 0 0 0
    (-B2 * a) 0 (-B * c2 - 3 * B2) 0 0 0 0
    (by unfold_fn; linear_combination e)
  have hD2 : D2 = 0 := cancel h2 h3 ha hb 2 0 0 0 (by linear_combination -e3)
  have hB2 : B2 = 0 := cancel h2 h3 ha hb 0 0 1 0 (by linear_combination -o0)
  subst hD2 hB2
  have hA2 : A2 - g = 0 := cancel h2 h3 ha hb 0 0 2 0 (by linear_combination -e0)
  have hD : c2 * D + 2 * g = 0 := cancel h2 h3 ha hb 2 0 0 1 (by linear_combination -e1)
  exact ⟨cancel h2 h3 ha hb 0 0 1 0 (by linear_combination -e2 - 6 * a * hA2 - 4 * a * hD),
    by linear_combination -o2, hD⟩

theorem lam_ne_phi_sq {be rho : K} (e : ι be * lam = ι rho * φ ^ 2) : be = 0 ∧ rho = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a * (3 * a ^ 3 * be - a ^ 3 * rho + 16 * b ^ 2 * be)) (-16 * a ^ 2 * b * (be - rho))
    (4 * (a ^ 3 * be + a ^ 3 * rho + 48 * b ^ 2 * be - 16 * b ^ 2 * rho)) (32 * a * b * (4 * be - rho))
    (2 * a ^ 2 * (25 * be - 3 * rho)) (-16 * b * (3 * be - rho)) (4 * a * (be + rho)) 0 (3 * be - rho) 0 0 0 0 0 0 0
    (by unfold_fn; linear_combination e)
  have : be = 0 := cancel h2 h3 ha hb 4 0 1 0 (by linear_combination e6 + 4 * a * e8)
  exact ⟨this, by linear_combination 3 * this - e8⟩

theorem nu_ne_last {al ka c4 c5 : K} (e : ι al * ν = ι ka * f ^ 2 + (ι c4 * l + ι c5 * n) * φ) : al = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (2 * a ^ 3 * al - a ^ 3 * c4 + 16 * al * b ^ 2 - 16 * b ^ 2 * ka) (8 * a * b * (al + c4 - 4 * ka))
    (-a ^ 2 * (-10 * al + c4 + 16 * ka)) (8 * b * (-5 * al + 3 * c4 - 4 * ka)) (a * (-10 * al + 5 * c4 - 32 * ka)) 0
    (-2 * al - 3 * c4 - 16 * ka) 0 0 (-a ^ 2 * c5) (8 * b * c5) (2 * a * c5) 0 (-c5) 0 0
    (by unfold_fn; linear_combination e)
  have h₁ : al + c4 - 4 * ka = 0 := cancel h2 h3 ha hb 3 0 1 1 (by linear_combination e1)
  have h₃ : -5 * al + 3 * c4 - 4 * ka = 0 := cancel h2 h3 ha hb 3 0 0 1 (by linear_combination e3)
  exact cancel h2 h3 ha hb 1 3 0 0 (by linear_combination -2 * e6 + 15 * h₁ - 7 * h₃)

omit h3 ha hb in
theorem phi_ne_ten {ka s1 s2 : K} (e : ι ka * φ = ι s1 * x * l ^ 2 + ι s2 * f * l) : ka = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (-a * (-a * ka + 4 * b * s2)) (-a ^ 2 * s1 - 4 * a ^ 2 * s2 - 8 * b * ka) (-2 * (a * ka + 6 * b * s2))
    (-2 * a * (3 * s1 + 8 * s2)) ka (-3 * (3 * s1 + 4 * s2)) 0 0 0 0 0 0 0 0 0 0
    (by unfold_fn; linear_combination e)
  exact e4

theorem phi_ne_twelve {ka p q si : K} (e : ι ka * (ι p + ι q * x) ^ 2 * φ = ι si * l ^ 3) :
    ka * p ^ 2 = 0 ∧ ka * q ^ 2 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a ^ 2 * (-a * si + ka * p ^ 2)) (-2 * ka * p * (-a ^ 2 * q + 4 * b * p))
    (a ^ 2 * ka * q ^ 2 - 9 * a ^ 2 * si - 2 * a * ka * p ^ 2 - 16 * b * ka * p * q)
    (-4 * ka * q * (a * p + 2 * b * q)) (-2 * a * ka * q ^ 2 - 27 * a * si + ka * p ^ 2) (2 * ka * p * q)
    (ka * q ^ 2 - 27 * si) 0 0 0 0 0 0 0 0 0
    (by unfold_fn; linear_combination e)
  have h₀ : ka * p ^ 2 - a * si = 0 := cancel h2 h3 ha hb 0 0 2 0 (by linear_combination e0)
  have h₅ : ka * p * q = 0 := cancel h2 h3 ha hb 1 0 0 0 (by linear_combination e5)
  have : si = 0 := pow_eq_zero_iff two_ne_zero |>.1 (cancel h2 h3 ha hb 0 3 1 0 (by
    linear_combination (ka * p * q) * h₅ - (ka * q ^ 2) * h₀ - a * si * e6))
  subst this
  exact ⟨by linear_combination h₀, by linear_combination e6⟩

theorem indep_six {s1 s2 s3 s4 s5 : K} (e : ι s1 * x * l + ι s2 * f + ι s3 * l + ι s4 * x * n + ι s5 * n = 0) :
    s1 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0 ∧ s5 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a * s3 + 4 * b * s2) (a * (s1 + 4 * s2)) (3 * s3) (3 * s1 + 4 * s2) 0 0 0 0 0 s5 s4 0 0 0 0 0
    (by unfold_fn; linear_combination e)
  have h₃ : s3 = 0 := cancel h2 h3 ha hb 0 1 0 0 (by linear_combination e2)
  have h₂ : s2 = 0 := cancel h2 h3 ha hb 2 0 0 1 (by linear_combination e0 - a * h₃)
  exact ⟨cancel h2 h3 ha hb 0 1 0 0 (by linear_combination e3 - 4 * h₂), h₂, h₃, o1, o0⟩

theorem indep_seven {s1 s2 s3 s4 : K} (e : ι s1 * n * l + ι s2 * x * l + ι s3 * f + ι s4 * x ^ 2 * n = 0) :
    s1 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (4 * b * s3) (a * (s2 + 4 * s3)) 0 (3 * s2 + 4 * s3) 0 0 0 0 0 (a * s1) 0 (3 * s1 + s4) 0 0 0 0
    (by unfold_fn; linear_combination e)
  have h₁ : s1 = 0 := cancel h2 h3 ha hb 0 0 1 0 (by linear_combination o0)
  have h₃ : s3 = 0 := cancel h2 h3 ha hb 2 0 0 1 (by linear_combination e0)
  exact ⟨h₁, cancel h2 h3 ha hb 0 1 0 0 (by linear_combination e3 - 4 * h₃), h₃, by linear_combination o2 - 3 * h₁⟩

theorem indep_eight {s1 s2 s3 s4 : K} (e : ι s1 * l ^ 2 + ι s2 * n * l + ι s3 * x ^ 2 * l + ι s4 * x * f = 0) :
    s1 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, o0, o1, o2, o3, o4, o5, o6⟩ := coeffs (a := a) (b := b) h2
    (a ^ 2 * s1) (4 * b * s4) (a * (6 * s1 + s3 + 4 * s4)) 0 (9 * s1 + 3 * s3 + 4 * s4) 0 0 0 0 (a * s2) 0 (3 * s2)
    0 0 0 0
    (by unfold_fn; linear_combination e)
  have h₁ : s1 = 0 := cancel h2 h3 ha hb 0 0 2 0 (by linear_combination e0)
  have h₄ : s4 = 0 := cancel h2 h3 ha hb 2 0 0 1 (by linear_combination e1)
  exact ⟨h₁, cancel h2 h3 ha hb 0 1 0 0 (by linear_combination o2),
    cancel h2 h3 ha hb 0 1 0 0 (by linear_combination e4 - 9 * h₁ - 4 * h₄), h₄⟩

omit h3 ha in
/-- `X'` is no square of a quotient of functions, up to a constant. -/
theorem phi_ne_sq {t w : Fn a b} {g c : K} (ht : t ≠ 0) (e : ι g * t ^ 2 * φ = ι c * w ^ 2) : g = 0 := by
  by_contra hg
  obtain ⟨t₀, t₁, rfl⟩ := exists_parts t
  obtain ⟨F, hF⟩ : ∃ F : K[X], F = X ^ 3 + C a * X + C b := ⟨_, rfl⟩
  have dF : F.natDegree = 3 := by rw [hF]; compute_degree!
  have hy : fnY a b ^ 2 = ofX a b F := hF ▸ fnY_sq
  obtain ⟨p, q, hw⟩ := exists_parts (w * (ofX a b t₀ - ofX a b t₁ * fnY a b))
  have hs : t₀ ^ 2 - t₁ ^ 2 * F ≠ 0 := fun h0 => by
    have : (ofX a b t₀ + ofX a b t₁ * fnY a b) * (ofX a b t₀ + ofX a b (-t₁) * fnY a b) = 0 := by
      have := congrArg (ofX a b) h0
      simp only [map_sub, map_mul, map_pow, map_zero, map_neg] at this ⊢
      linear_combination this - ofX a b t₁ ^ 2 * hy
    obtain ⟨h₀, h₁⟩ := parts_eq_zero ((mul_eq_zero.1 this).resolve_left ht)
    exact ht (by rw [h₀, neg_eq_zero.1 h₁]; simp)
  generalize hS : t₀ ^ 2 - t₁ ^ 2 * F = s at hs
  obtain ⟨e₀, e₁⟩ := parts_eq_zero (a := a) (b := b) (p := C g * s ^ 2 * dX a b - C c * (p ^ 2 + q ^ 2 * F))
    (q := -(C c * (2 * p * q))) (by
      simp only [← hS, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, ofX_C, ← hy]
      linear_combination (ofX a b t₀ - ofX a b t₁ * fnY a b) ^ 2 * e
        + ι c * (w * (ofX a b t₀ - ofX a b t₁ * fnY a b) + (ofX a b p + ofX a b q * fnY a b)) * hw)
  have hl : C g * s ^ 2 * dX a b ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.2 hg) (pow_ne_zero 2 hs))
    fun h => by simpa [h] using natDegree_dX (a := a) (b := b)
  have hc : c ≠ 0 := by rintro rfl; exact hl (by simpa using e₀)
  have two : (2 : K[X]) ≠ 0 := fun h => h2 (C_eq_zero.1 (by rwa [map_ofNat]))
  have dl : (C g * s ^ 2 * dX a b).natDegree = 2 * s.natDegree + 4 := by
    rw [natDegree_mul (left_ne_zero_of_mul hl) (right_ne_zero_of_mul hl), natDegree_C_mul hg, natDegree_pow,
      natDegree_dX]
  rcases mul_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 e₁)).resolve_left (C_ne_zero.2 hc)) with h | rfl
  · obtain rfl := (mul_eq_zero.1 h).resolve_left two
    have e₂ : C g * s ^ 2 * dX a b = C c * (q ^ 2 * F) := by linear_combination e₀
    have hq : q ^ 2 * F ≠ 0 := right_ne_zero_of_mul (e₂ ▸ hl)
    rw [e₂, natDegree_C_mul hc, natDegree_mul (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq), natDegree_pow,
      dF] at dl
    omega
  · obtain ⟨r, rfl⟩ : s ∣ p := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨C (c⁻¹ * g) * dX a b, by
      have : (C c⁻¹ : K[X]) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      rw [map_mul]
      linear_combination (-C c⁻¹) * e₀ - p ^ 2 * this⟩
    have e₂ : C g * dX a b = C c * r ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hs) (by linear_combination e₀)
    have dr : r.natDegree ≤ 2 := by
      have := congrArg natDegree e₂
      rw [natDegree_C_mul hg, natDegree_C_mul hc, natDegree_pow, natDegree_dX] at this
      omega
    obtain ⟨r₀, r₁, r₂, rfl⟩ : ∃ r₀ r₁ r₂, r = C r₀ + C r₁ * X + C r₂ * X ^ 2 :=
      ⟨r.coeff 0, r.coeff 1, r.coeff 2, by
        conv_lhs => rw [as_sum_range_C_mul_X_pow' r (Nat.lt_succ_of_le dr)]
        simp [Finset.sum_range_succ]⟩
    have e := congrArg (ofX a b) e₂
    obtain ⟨-, e1, -, e3, e4, -⟩ := coeffs (a := a) (b := b) h2 (g * a ^ 2 - c * r₀ ^ 2) (-8 * b * g - 2 * c * r₀ * r₁)
      (-2 * a * g - c * (r₁ ^ 2 + 2 * r₀ * r₂)) (-2 * c * r₁ * r₂) (g - c * r₂ ^ 2) 0 0 0 0 0 0 0 0 0 0 0
      (by clear hy hw hS hl dl e₀ e₁ e₂ dr; unfold_fn; linear_combination e)
    have : 2 ^ 3 * b * g ^ 2 = 0 := by linear_combination -g * e1 - 2 * c * r₀ * r₁ * e4 + c * r₀ * r₂ * e3
    simp [h2, hb, hg] at this

end NistP.LowerBound
