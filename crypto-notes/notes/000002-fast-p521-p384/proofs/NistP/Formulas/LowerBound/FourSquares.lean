import NistP.Formulas.Doubling.PlaneDbl4m4s
import NistP.Formulas.LowerBound.Reductions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The first round of the slope plane cannot be four squarings

The slope plane doubles in two rounds of four multiplications (`plane-dbl-4m4s`). With `F = σ e - (e + t)²` the results are
`σ' = e³ σ`, `t' = F²`, `e' = t² F - σ' - t'` and `η' = η F`, for free `σ, t, e, η`. In any program of two rounds of four
products for these results, the first round, at `η = 0` and up to terms of lower degree, spans `⟨e², σ e, t e, t²⟩`. A
square `(x σ + y t + z e)²` in that space has `x = 0`, and such squares span three dimensions only. So at most three of
the four products are squares. The factors need not be homogeneous, and `η` may enter any of them. Four squares do not do
for `σ', t', e'` alone either, however wide round 2 is (`not_four_squares_wide`); five do.

**The proof.** At `η = 0` the result `η F` vanishes, so the parts of degree four of round 2 span three dimensions at most,
and they span `F², t² F, e³ σ`. A member `α F² + β t² F + γ e³ σ` is a product of two quadratic forms only if `γ = 0` and
`F` is a factor, or `α = β = 0` and the factors are `e²` and `σ e` (`classify`, by the fifteen coefficients). For a round 2 of any
width: four lines, no three through a point, meet in three pairs of points `p, q`, and their squares do not tell `q + s p` from
`q - s p`. For `e³ σ` this puts the three diagonals `p q` through `e = σ = 0`, but they do not meet in a point. If three of the
lines pass through a point, it is `e = σ = 0`, and `F²` and `t² F` fail the test on the line `σ = 0`.

**Not covered.** The span of round 1 if round 2 has four products without `η'` (other first rounds exist, by
`c e³ t = e² (s² + c e t) - (s e)²` with `s = σ - 2 t`), further inputs such as a
fourth value of weight one for `a = -3`, a fixed `a` or curve (the scale then satisfies a quartic relation), and results handed on in
another form.
-/
namespace NistP.LowerBound.FourSquares

open MvPolynomial

variable {K : Type*} [Field K]

/-- The value `F` of the slope plane. -/
def planeF {R : Type*} [CommRing R] (s t e : R) : R := s * e - (e + t) ^ 2

section Three

local notation "σ" => (X 0 : A _)
local notation "t" => (X 1 : A _)
local notation "e" => (X 2 : A _)

/-- `F = σ e - (e + t)²` in the free variables `σ, t, e`. -/
noncomputable abbrev F : A K := planeF σ t e

/-- The quadratic form with the coefficients `a` at `σ², σ t, σ e, t², t e, e²`. -/
noncomputable def quad (a : Fin 6 → K) : A K :=
  C (a 0) * σ ^ 2 + C (a 1) * (σ * t) + C (a 2) * (σ * e) + C (a 3) * t ^ 2 + C (a 4) * (t * e)
    + C (a 5) * e ^ 2

/-- `α F² + β t² F + γ e³ σ` for `v = (α, β, γ)`. -/
noncomputable def net (v : Fin 3 → K) : A K := C (v 0) * F ^ 2 + C (v 1) * (t ^ 2 * F) + C (v 2) * (e ^ 3 * σ)

/-- `quad` as a linear map. -/
noncomputable def quadMap : (Fin 6 → K) →ₗ[K] A K where
  toFun := quad
  map_add' a b := by simp only [quad, Pi.add_apply, map_add]; ring
  map_smul' c a := by simp only [quad, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul]; ring

/-- `net` as a linear map. -/
noncomputable def netMap : (Fin 3 → K) →ₗ[K] A K where
  toFun := net
  map_add' a b := by simp only [net, Pi.add_apply, map_add]; ring
  map_smul' c a := by simp only [net, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul]; ring

/-- The quadratic forms. -/
noncomputable def quads (K : Type*) [Field K] : Submodule K (A K) := LinearMap.range (quadMap (K := K))

/-! ## Coefficients -/

/-- Polynomials in `σ, t, e` as polynomials in `σ` over polynomials in `t` over polynomials in `e`. -/
noncomputable def nest : A K →ₐ[K] Polynomial (Polynomial (Polynomial K)) :=
  aeval ![(Polynomial.X : Polynomial (Polynomial (Polynomial K))), Polynomial.C Polynomial.X,
    Polynomial.C (Polynomial.C Polynomial.X)]

/-- The coefficient of `σ^i t^j e^k`. -/
noncomputable def cf (i j k : ℕ) : A K →ₗ[K] K where
  toFun p := (((nest p).coeff i).coeff j).coeff k
  map_add' p q := by simp [Polynomial.coeff_add]
  map_smul' c p := by simp [Polynomial.coeff_smul]

/-- A term `c σ^i t^j e^k`. -/
noncomputable def mono (c : K) (i j k : ℕ) : A K := C c * σ ^ i * t ^ j * e ^ k

theorem cf_mono (c : K) (i j k i' j' k' : ℕ) :
    cf i' j' k' (mono c i j k) = if i' = i ∧ j' = j ∧ k' = k then c else 0 := by
  have he : nest (mono c i j k) = Polynomial.C (Polynomial.C (Polynomial.C c * Polynomial.X ^ k)
      * Polynomial.X ^ j) * Polynomial.X ^ i := by
    simp only [mono, nest, map_mul, map_pow, aeval_C, aeval_X, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  change (((nest (mono c i j k)).coeff i').coeff j').coeff k' = _
  rw [he, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i' = i
  · rw [ite_eq_left hi, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j' = j
    · rw [ite_eq_left hj, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k' = k
      · simp [hi, hj, hk]
      · simp [hk]
    · simp [hj]
  · simp [hi]

/-- The fifteen coefficients of a product of two quadratic forms. -/
theorem quad_mul (a b : Fin 6 → K) : quad a * quad b =
    mono (a 0 * b 0) 4 0 0 + mono (a 0 * b 1 + a 1 * b 0) 3 1 0 + mono (a 0 * b 2 + a 2 * b 0) 3 0 1
    + mono (a 0 * b 3 + a 1 * b 1 + a 3 * b 0) 2 2 0 + mono (a 0 * b 4 + a 1 * b 2 + a 2 * b 1 + a 4 * b 0) 2 1 1
    + mono (a 0 * b 5 + a 2 * b 2 + a 5 * b 0) 2 0 2 + mono (a 1 * b 3 + a 3 * b 1) 1 3 0
    + mono (a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1) 1 2 1
    + mono (a 1 * b 5 + a 2 * b 4 + a 4 * b 2 + a 5 * b 1) 1 1 2 + mono (a 2 * b 5 + a 5 * b 2) 1 0 3
    + mono (a 3 * b 3) 0 4 0 + mono (a 3 * b 4 + a 4 * b 3) 0 3 1 + mono (a 3 * b 5 + a 4 * b 4 + a 5 * b 3) 0 2 2
    + mono (a 4 * b 5 + a 5 * b 4) 0 1 3 + mono (a 5 * b 5) 0 0 4 := by
  simp only [quad, mono, map_add, map_mul]; ring

theorem net_eq (v : Fin 3 → K) : net v =
    mono (v 0) 2 0 2 + mono (-2 * v 0 + v 2) 1 0 3 + mono (-4 * v 0) 1 1 2 + mono (-2 * v 0 + v 1) 1 2 1
    + mono (v 0) 0 0 4 + mono (4 * v 0) 0 1 3 + mono (6 * v 0 - v 1) 0 2 2 + mono (4 * v 0 - 2 * v 1) 0 3 1
    + mono (v 0 - v 1) 0 4 0 := by
  simp only [net, F, planeF, mono, map_add, map_sub, map_mul, map_neg, map_ofNat]; ring

theorem quad_eq (a : Fin 6 → K) : quad a = mono (a 0) 2 0 0 + mono (a 1) 1 1 0 + mono (a 2) 1 0 1
    + mono (a 3) 0 2 0 + mono (a 4) 0 1 1 + mono (a 5) 0 0 2 := by
  simp only [quad, mono]; ring

theorem quad_injective : Function.Injective (quad (K := K)) := fun a b h => by
  have c := fun i j k => congrArg (cf i j k) h
  simp only [quad_eq, map_add, cf_mono] at c
  funext m
  fin_cases m
  · simpa using c 2 0 0
  · simpa using c 1 1 0
  · simpa using c 1 0 1
  · simpa using c 0 2 0
  · simpa using c 0 1 1
  · simpa using c 0 0 2

theorem net_injective : Function.Injective (net (K := K)) := fun v w h => by
  have c := fun i j k => congrArg (cf i j k) h
  simp only [net_eq, map_add, cf_mono] at c
  have h0 := c 2 0 2
  have h1 := c 1 2 1
  have h2 := c 1 0 3
  norm_num at h0 h1 h2
  funext m
  fin_cases m
  · exact h0
  · simpa [h0] using h1
  · simpa [h0] using h2

/-! ## Which members of the net are products of two quadratic forms -/

/-- The coefficient conditions for `quad a * quad b = net ![α, β, γ]`. -/
structure Eqs (a b : Fin 6 → K) (α β γ : K) : Prop where
  c1 : a 0 * b 0 = 0
  c2 : a 0 * b 1 + a 1 * b 0 = 0
  c3 : a 0 * b 2 + a 2 * b 0 = 0
  c4 : a 0 * b 3 + a 1 * b 1 + a 3 * b 0 = 0
  c5 : a 0 * b 4 + a 1 * b 2 + a 2 * b 1 + a 4 * b 0 = 0
  c6 : a 0 * b 5 + a 2 * b 2 + a 5 * b 0 = α
  c7 : a 1 * b 3 + a 3 * b 1 = 0
  c8 : a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1 = -2 * α + β
  c9 : a 1 * b 5 + a 2 * b 4 + a 4 * b 2 + a 5 * b 1 = -4 * α
  c10 : a 2 * b 5 + a 5 * b 2 = -2 * α + γ
  c11 : a 3 * b 3 = α - β
  c12 : a 3 * b 4 + a 4 * b 3 = 4 * α - 2 * β
  c13 : a 3 * b 5 + a 4 * b 4 + a 5 * b 3 = 6 * α - β
  c14 : a 4 * b 5 + a 5 * b 4 = 4 * α
  c15 : a 5 * b 5 = α

theorem eqs_of_mul {a b : Fin 6 → K} {v : Fin 3 → K} (h : quad a * quad b = net v) :
    Eqs a b (v 0) (v 1) (v 2) := by
  have c := fun i j k => congrArg (cf i j k) h
  simp only [quad_mul, net_eq, map_add, cf_mono] at c
  exact ⟨by simpa using c 4 0 0, by simpa using c 3 1 0, by simpa using c 3 0 1, by simpa using c 2 2 0,
    by simpa using c 2 1 1, by simpa using c 2 0 2, by simpa using c 1 3 0, by simpa using c 1 2 1,
    by simpa using c 1 1 2, by simpa using c 1 0 3, by simpa using c 0 4 0, by simpa using c 0 3 1,
    by simpa using c 0 2 2, by simpa using c 0 1 3, by simpa using c 0 0 4⟩

variable {a b : Fin 6 → K} {α β γ : K}

theorem Eqs.symm (h : Eqs a b α β γ) : Eqs b a α β γ :=
  ⟨by linear_combination h.c1, by linear_combination h.c2, by linear_combination h.c3, by linear_combination h.c4,
    by linear_combination h.c5, by linear_combination h.c6, by linear_combination h.c7, by linear_combination h.c8,
    by linear_combination h.c9, by linear_combination h.c10, by linear_combination h.c11,
    by linear_combination h.c12, by linear_combination h.c13, by linear_combination h.c14,
    by linear_combination h.c15⟩

/-- `quad a` is a multiple of `F`. -/
def IsF (a : Fin 6 → K) : Prop := a 0 = 0 ∧ a 1 = 0 ∧ a 3 = -a 2 ∧ a 4 = -2 * a 2 ∧ a 5 = -a 2
/-- `quad a` is a multiple of `e²`. -/
def IsE2 (a : Fin 6 → K) : Prop := a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0
/-- `quad a` is a multiple of `σ e`. -/
def IsSE (a : Fin 6 → K) : Prop := a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0

/-- What `classify` concludes. -/
def Result (a b : Fin 6 → K) (α β γ : K) : Prop :=
  a = 0 ∨ b = 0 ∨ (γ = 0 ∧ (IsF a ∨ IsF b)) ∨ (α = 0 ∧ β = 0 ∧ ((IsE2 a ∧ IsSE b) ∨ (IsE2 b ∧ IsSE a)))

theorem Result.symm (h : Result a b α β γ) : Result b a α β γ := by
  rcases h with h | h | ⟨h, h'⟩ | ⟨h, h', h''⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inl ⟨h, h'.symm⟩))
  · exact .inr (.inr (.inr ⟨h, h', h''.symm⟩))

theorem vec_zero (h0 : a 0 = 0) (h1 : a 1 = 0) (h2 : a 2 = 0) (h3 : a 3 = 0) (h4 : a 4 = 0) (h5 : a 5 = 0) :
    a = 0 := by
  funext i; fin_cases i <;> assumption

variable (h2 : (2 : K) ≠ 0)
include h2

/-- The core: `σ` enters both factors only as `σ e`, so that `quad a = a₂ F + r` and `quad b = b₂ F + s` with binary
forms `r = r₃ t² + r₄ t e + r₅ e²` and `s`, and `r s = γ e² (e + t)²`. Here `r₃ = 0` and `γ ≠ 0`. -/
theorem core' (h : Eqs a b α β γ) (ha0 : a 0 = 0) (ha1 : a 1 = 0) (hb0 : b 0 = 0) (hb1 : b 1 = 0)
    (hr3 : a 3 + a 2 = 0) (hγ : γ ≠ 0) : α = 0 ∧ β = 0 ∧ IsE2 a ∧ IsSE b := by
  have f6 : a 2 * b 2 = α := by linear_combination h.c6 - b 5 * ha0 - a 5 * hb0
  have f8 : a 2 * b 3 + a 3 * b 2 = -2 * α + β := by linear_combination h.c8 - b 4 * ha1 - a 4 * hb1
  have f9 : a 2 * b 4 + a 4 * b 2 = -4 * α := by linear_combination h.c9 - b 5 * ha1 - a 5 * hb1
  have f10 := h.c10
  have f11 := h.c11
  have f12 := h.c12
  have f13 := h.c13
  have f14 := h.c14
  have f15 := h.c15
  have E2 : (a 3 + a 2) * (b 4 + 2 * b 2) + (a 4 + 2 * a 2) * (b 3 + b 2) = 0 := by
    linear_combination f12 + 2 * f8 + f9 + 4 * f6
  have E3 : (a 3 + a 2) * (b 5 + b 2) + (a 4 + 2 * a 2) * (b 4 + 2 * b 2) + (a 5 + a 2) * (b 3 + b 2) = γ := by
    linear_combination f13 + f8 + f10 + 2 * f9 + 6 * f6
  have E4 : (a 4 + 2 * a 2) * (b 5 + b 2) + (a 5 + a 2) * (b 4 + 2 * b 2) = 2 * γ := by
    linear_combination f14 + f9 + 2 * f10 + 4 * f6
  have E5 : (a 5 + a 2) * (b 5 + b 2) = γ := by linear_combination f15 + f10 + f6
  have L1 : a 2 * (b 3 + b 2) + b 2 * (a 3 + a 2) = β := by linear_combination f8 + 2 * f6
  have L2 : a 2 * (b 4 + 2 * b 2) + b 2 * (a 4 + 2 * a 2) = 0 := by linear_combination f9 + 4 * f6
  have L3 : a 2 * (b 5 + b 2) + b 2 * (a 5 + a 2) = γ := by linear_combination f10 + 2 * f6
  rw [hr3, zero_mul, zero_add] at E2 E3
  rw [hr3, mul_zero, add_zero] at L1
  rcases mul_eq_zero.1 E2 with hr4 | hs3
  · rw [hr4, zero_mul, zero_add] at E3 E4
    rw [hr4, mul_zero, add_zero] at L2
    have hr5 : a 5 + a 2 ≠ 0 := fun h0 => hγ (by rw [← E3, h0, zero_mul])
    have hs4 : b 4 + 2 * b 2 ≠ 0 := fun h0 => mul_ne_zero h2 hγ (by rw [← E4, h0, mul_zero])
    have ha2 : a 2 = 0 := (mul_eq_zero.1 L2).resolve_right hs4
    have hb3 : b 3 = 0 := mul_left_cancel₀ hr5 (by linear_combination E3 - L3 + (b 5 + b 2) * ha2)
    have hb4 : b 4 = 0 := mul_left_cancel₀ hr5 (by linear_combination E4 - 2 * L3 + 2 * (b 5 + b 2) * ha2)
    have hb5 : b 5 = 0 := mul_left_cancel₀ hr5 (by linear_combination E5 - L3 + (b 5 + b 2) * ha2)
    refine ⟨by rw [← f6, ha2, zero_mul], by linear_combination -L1 + (b 3 + b 2) * ha2,
      ⟨ha0, ha1, ha2, by linear_combination hr3 - ha2, by linear_combination hr4 - 2 * ha2⟩,
      ⟨hb0, hb1, hb3, hb4, hb5⟩⟩
  · exfalso
    rw [hs3, mul_zero, add_zero] at E3
    have sq : ((a 4 + 2 * a 2) * (b 5 + b 2) - (a 5 + a 2) * (b 4 + 2 * b 2)) ^ 2 = 0 := by
      linear_combination ((a 4 + 2 * a 2) * (b 5 + b 2) + (a 5 + a 2) * (b 4 + 2 * b 2) + 2 * γ) * E4
        - 4 * ((a 5 + a 2) * (b 5 + b 2)) * E3 - 4 * γ * E5
    have eq : (a 4 + 2 * a 2) * (b 5 + b 2) - (a 5 + a 2) * (b 4 + 2 * b 2) = 0 := pow_eq_zero_iff (by norm_num) |>.1 sq
    have hr4 : a 4 + 2 * a 2 ≠ 0 := fun h0 => hγ (by rw [← E3, h0, zero_mul])
    exact mul_ne_zero hγ hr4 (by linear_combination -(a 4 + 2 * a 2) * L3 + (a 5 + a 2) * L2 + a 2 * eq)

/-- The core, in general. -/
theorem core (h : Eqs a b α β γ) (ha0 : a 0 = 0) (ha1 : a 1 = 0) (hb0 : b 0 = 0) (hb1 : b 1 = 0) :
    Result a b α β γ := by
  have f6 : a 2 * b 2 = α := by linear_combination h.c6 - b 5 * ha0 - a 5 * hb0
  have f8 : a 2 * b 3 + a 3 * b 2 = -2 * α + β := by linear_combination h.c8 - b 4 * ha1 - a 4 * hb1
  have f9 : a 2 * b 4 + a 4 * b 2 = -4 * α := by linear_combination h.c9 - b 5 * ha1 - a 5 * hb1
  have E1 : (a 3 + a 2) * (b 3 + b 2) = 0 := by linear_combination h.c11 + f8 + f6
  by_cases hγ : γ = 0
  · subst hγ
    have E2 : (a 3 + a 2) * (b 4 + 2 * b 2) + (a 4 + 2 * a 2) * (b 3 + b 2) = 0 := by
      linear_combination h.c12 + 2 * f8 + f9 + 4 * f6
    have E3 : (a 3 + a 2) * (b 5 + b 2) + (a 4 + 2 * a 2) * (b 4 + 2 * b 2) + (a 5 + a 2) * (b 3 + b 2) = 0 := by
      linear_combination h.c13 + f8 + h.c10 + 2 * f9 + 6 * f6
    have E4 : (a 4 + 2 * a 2) * (b 5 + b 2) + (a 5 + a 2) * (b 4 + 2 * b 2) = 0 := by
      linear_combination h.c14 + f9 + 2 * h.c10 + 4 * f6
    have E5 : (a 5 + a 2) * (b 5 + b 2) = 0 := by linear_combination h.c15 + h.c10 + f6
    have sF : b 3 + b 2 = 0 → b 4 + 2 * b 2 = 0 → b 5 + b 2 = 0 → IsF b := fun h3 h4 h5 =>
      ⟨hb0, hb1, by linear_combination h3, by linear_combination h4, by linear_combination h5⟩
    have rF : a 3 + a 2 = 0 → a 4 + 2 * a 2 = 0 → a 5 + a 2 = 0 → IsF a := fun h3 h4 h5 =>
      ⟨ha0, ha1, by linear_combination h3, by linear_combination h4, by linear_combination h5⟩
    refine .inr (.inr (.inl ⟨rfl, ?_⟩))
    by_cases hr3 : a 3 + a 2 = 0
    · rw [hr3, zero_mul, zero_add] at E2 E3
      by_cases hr4 : a 4 + 2 * a 2 = 0
      · rw [hr4, zero_mul, zero_add] at E3 E4
        by_cases hr5 : a 5 + a 2 = 0
        · exact .inl (rF hr3 hr4 hr5)
        · exact .inr (sF ((mul_eq_zero.1 E3).resolve_left hr5) ((mul_eq_zero.1 E4).resolve_left hr5)
            ((mul_eq_zero.1 E5).resolve_left hr5))
      · have s3 := (mul_eq_zero.1 E2).resolve_left hr4
        rw [s3, mul_zero, add_zero] at E3
        have s4 := (mul_eq_zero.1 E3).resolve_left hr4
        rw [s4, mul_zero, add_zero] at E4
        exact .inr (sF s3 s4 ((mul_eq_zero.1 E4).resolve_left hr4))
    · have s3 := (mul_eq_zero.1 E1).resolve_left hr3
      rw [s3, mul_zero, add_zero] at E2 E3
      have s4 := (mul_eq_zero.1 E2).resolve_left hr3
      rw [s4, mul_zero, add_zero] at E3
      exact .inr (sF s3 s4 ((mul_eq_zero.1 E3).resolve_left hr3))
  · rcases mul_eq_zero.1 E1 with hr3 | hs3
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := core' h2 h ha0 ha1 hb0 hb1 hr3 hγ
      exact .inr (.inr (.inr ⟨h₁, h₂, .inl ⟨h₃, h₄⟩⟩))
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := core' h2 h.symm hb0 hb1 ha0 ha1 hs3 hγ
      exact .inr (.inr (.inr ⟨h₁, h₂, .inr ⟨h₃, h₄⟩⟩))

theorem mainB (h : Eqs a b α β γ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha1 : a 1 = 0) : Result a b α β γ := by
  by_cases hb1 : b 1 = 0
  · exact core h2 h ha0 ha1 hb0 hb1
  · have ha2 : a 2 = 0 := (mul_eq_zero.1 (show a 2 * b 1 = 0 by
      linear_combination h.c5 - b 4 * ha0 - b 2 * ha1 - a 4 * hb0)).resolve_right hb1
    have ha3 : a 3 = 0 := (mul_eq_zero.1 (show a 3 * b 1 = 0 by
      linear_combination h.c7 - b 3 * ha1)).resolve_right hb1
    have hα : α = 0 := by linear_combination -h.c6 + b 5 * ha0 + b 2 * ha2 + a 5 * hb0
    have hβ : β = 0 := by linear_combination h.c11 - b 3 * ha3 + hα
    have ha4 : a 4 = 0 := (mul_eq_zero.1 (show a 4 * b 1 = 0 by
      linear_combination h.c8 - b 4 * ha1 - b 3 * ha2 - b 2 * ha3 - 2 * hα + hβ)).resolve_right hb1
    have ha5 : a 5 = 0 := (mul_eq_zero.1 (show a 5 * b 1 = 0 by
      linear_combination h.c9 - b 5 * ha1 - b 4 * ha2 - b 2 * ha4 - 4 * hα)).resolve_right hb1
    exact .inl (vec_zero ha0 ha1 ha2 ha3 ha4 ha5)

theorem mainA (h : Eqs a b α β γ) (ha0 : a 0 = 0) : Result a b α β γ := by
  by_cases hb0 : b 0 = 0
  · rcases mul_eq_zero.1 (show a 1 * b 1 = 0 by linear_combination h.c4 - b 3 * ha0 - a 3 * hb0) with ha1 | hb1
    · exact mainB h2 h ha0 hb0 ha1
    · exact (mainB h2 h.symm hb0 ha0 hb1).symm
  · have ha1 : a 1 = 0 := (mul_eq_zero.1 (show a 1 * b 0 = 0 by
      linear_combination h.c2 - b 1 * ha0)).resolve_right hb0
    have ha2 : a 2 = 0 := (mul_eq_zero.1 (show a 2 * b 0 = 0 by
      linear_combination h.c3 - b 2 * ha0)).resolve_right hb0
    have ha3 : a 3 = 0 := (mul_eq_zero.1 (show a 3 * b 0 = 0 by
      linear_combination h.c4 - b 3 * ha0 - b 1 * ha1)).resolve_right hb0
    have ha4 : a 4 = 0 := (mul_eq_zero.1 (show a 4 * b 0 = 0 by
      linear_combination h.c5 - b 4 * ha0 - b 2 * ha1 - b 1 * ha2)).resolve_right hb0
    have hβ : β = 2 * α := by linear_combination -h.c8 + b 4 * ha1 + b 3 * ha2 + b 2 * ha3 + b 1 * ha4
    have hα : α = 0 := by linear_combination h.c11 - b 3 * ha3 - hβ
    have ha5 : a 5 = 0 := (mul_eq_zero.1 (show a 5 * b 0 = 0 by
      linear_combination h.c6 - b 5 * ha0 - b 2 * ha2 + hα)).resolve_right hb0
    exact .inl (vec_zero ha0 ha1 ha2 ha3 ha4 ha5)

/-- The members of the net `α F² + β t² F + γ e³ σ` that are products of two quadratic forms: either a factor is
zero, or `γ = 0` and one factor is a multiple of `F`, or `α = β = 0` and the factors are multiples of `e²` and
`σ e`. -/
theorem classify (h : Eqs a b α β γ) : Result a b α β γ := by
  rcases mul_eq_zero.1 h.c1 with ha0 | hb0
  · exact mainA h2 h ha0
  · exact (mainA h2 h.symm hb0).symm

omit h2 in
theorem F_eq : (F : A K) = quad ![0, 0, 1, -1, -2, -1] := by
  simp only [F, planeF, quad, Matrix.cons_val, map_zero, map_one, map_neg, map_ofNat]; ring

omit h2 in
theorem F_ne_zero : (F : A K) ≠ 0 := fun h => by
  have := congrArg (cf 1 0 1) h
  simp [F_eq, quad_eq, cf_mono] at this

/-- What one product of round 2 in the net tells about a space `U` that holds its factors. -/
theorem factors_mem {U : Submodule K (A K)} {v : Fin 3 → K} (ha : quad a ∈ U) (hb : quad b ∈ U)
    (h : quad a * quad b = net v) : C (v 0) * F + C (v 1) * t ^ 2 ∈ U ∧ (v 0 ≠ 0 → F ∈ U) ∧
      (v 2 ≠ 0 → e ^ 2 ∈ U ∧ σ * e ∈ U) := by
  have zero : quad a * quad b = 0 → v = 0 := fun h0 => net_injective (by rw [← h, h0]; simp [net])
  have triv : v = 0 → C (v 0) * F + C (v 1) * t ^ 2 ∈ U ∧ (v 0 ≠ 0 → F ∈ U) ∧
      (v 2 ≠ 0 → e ^ 2 ∈ U ∧ σ * e ∈ U) := by rintro rfl; simp
  have unit : ∀ {c : K} {y : A K}, c ≠ 0 → C c * y ∈ U → y ∈ U := fun hc hy => by
    rwa [← smul_eq_C_mul, Submodule.smul_mem_iff _ hc] at hy
  have caseF : ∀ {a b : Fin 6 → K}, quad a ∈ U → quad b ∈ U → quad a * quad b = net v → v 2 = 0 → IsF a →
      C (v 0) * F + C (v 1) * t ^ 2 ∈ U ∧ (v 0 ≠ 0 → F ∈ U) ∧ (v 2 ≠ 0 → e ^ 2 ∈ U ∧ σ * e ∈ U) := by
    intro a b ha hb h hγ ⟨h0, h1, h3, h4, h5⟩
    have ea : quad a = C (a 2) * F := by
      simp only [quad, F, planeF, h0, h1, h3, h4, h5, map_zero, map_neg, map_mul, map_ofNat]; ring
    have eb : C (a 2) * quad b = C (v 0) * F + C (v 1) * t ^ 2 := mul_left_cancel₀ F_ne_zero (by
      rw [ea, net, hγ, map_zero] at h; linear_combination h)
    refine ⟨eb ▸ (smul_eq_C_mul (quad b) (a 2)) ▸ U.smul_mem _ hb, fun hv => unit (fun h0 => hv ?_) (ea ▸ ha),
      fun hv => absurd hγ hv⟩
    have : v = 0 := net_injective (by rw [← h, ea, h0]; simp [net])
    rw [this]; rfl
  have caseE : ∀ {a b : Fin 6 → K}, quad a ∈ U → quad b ∈ U → quad a * quad b = net v → v 0 = 0 → v 1 = 0 →
      IsE2 a → IsSE b →
      C (v 0) * F + C (v 1) * t ^ 2 ∈ U ∧ (v 0 ≠ 0 → F ∈ U) ∧ (v 2 ≠ 0 → e ^ 2 ∈ U ∧ σ * e ∈ U) := by
    intro a b ha hb h hα hβ ⟨h0, h1, h2, h3, h4⟩ ⟨k0, k1, k3, k4, k5⟩
    have ea : quad a = C (a 5) * e ^ 2 := by simp [quad, h0, h1, h2, h3, h4]
    have eb : quad b = C (b 2) * (σ * e) := by simp [quad, k0, k1, k3, k4, k5]
    have nz : ∀ {c : K}, (c = 0 → quad a * quad b = 0) → v 2 ≠ 0 → c ≠ 0 := fun hc hv h0 => hv (by
      have : v = 0 := net_injective (by rw [← h, hc h0]; simp [net])
      rw [this]; rfl)
    exact ⟨by simp [hα, hβ], fun hv => absurd hα hv, fun hv =>
      ⟨unit (nz (fun h0 => by simp [ea, h0]) hv) (ea ▸ ha), unit (nz (fun h0 => by simp [eb, h0]) hv) (eb ▸ hb)⟩⟩
  rcases classify h2 (eqs_of_mul h) with rfl | rfl | ⟨hγ, hF | hF⟩ | ⟨hα, hβ, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact triv (zero (by simp [quad]))
  · exact triv (zero (by simp [quad]))
  · exact caseF ha hb h hγ hF
  · exact caseF hb ha (mul_comm (quad a) _ ▸ h) hγ hF
  · exact caseE ha hb h hα hβ h₁ h₂
  · exact caseE hb ha (mul_comm (quad a) _ ▸ h) hα hβ h₁ h₂

/-- The space of round 1. -/
noncomputable abbrev roundOne (K : Type*) [Field K] : Submodule K (A K) :=
  Submodule.span K {e ^ 2, σ * e, t * e, t ^ 2}

omit h2 in
theorem four_le_finrank_roundOne : 4 ≤ Module.finrank K (roundOne K) := by
  have li : LinearIndependent K ![(e ^ 2 : A K), σ * e, t * e, t ^ 2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have : quad ![0, 0, c 1, c 3, c 2, c 0] = quad 0 := by
      simp only [Fin.sum_univ_four, Matrix.cons_val, smul_eq_C_mul] at hc
      simp only [quad, Matrix.cons_val, Pi.zero_apply, map_zero]
      linear_combination hc
    have z := congrFun (quad_injective this)
    intro i
    fin_cases i
    exacts [z 5, z 2, z 4, z 3]
  have := finrank_span_eq_card li
  have r : Set.range ![(e ^ 2 : A K), σ * e, t * e, t ^ 2] = {e ^ 2, σ * e, t * e, t ^ 2} := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, Set.union_empty]
  rw [r] at this
  simpa using this.ge

/-- Quadratic forms whose products span the net and no more than three dimensions span `roundOne` at least. -/
theorem roundOne_le {ι : Type*} [Fintype ι] {U : Submodule K (A K)} (hU : U ≤ quads K) {f g : ι → A K}
    (hf : ∀ j, f j ∈ U) (hg : ∀ j, g j ∈ U)
    (h3 : Module.finrank K (Submodule.span K (Set.range fun j => f j * g j)) ≤ 3)
    (hN : ∀ v, net v ∈ Submodule.span K (Set.range fun j => f j * g j)) : roundOne K ≤ U := by
  have fin : FiniteDimensional K (Submodule.span K (Set.range fun j => f j * g j)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have eqN : LinearMap.range (netMap (K := K)) = Submodule.span K (Set.range fun j => f j * g j) :=
    Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v, rfl⟩; exact hN v) (by
      rw [LinearMap.finrank_range_of_inj (f := netMap) net_injective]; simpa using h3)
  have hv : ∀ j, ∃ v, net v = f j * g j := fun j =>
    (eqN.ge (Submodule.subset_span ⟨j, rfl⟩) : f j * g j ∈ LinearMap.range netMap)
  choose v hv using hv
  have key : ∀ j, C (v j 0) * F + C (v j 1) * t ^ 2 ∈ U ∧ (v j 0 ≠ 0 → F ∈ U) ∧
      (v j 2 ≠ 0 → e ^ 2 ∈ U ∧ σ * e ∈ U) := fun j => by
    obtain ⟨a, ha⟩ := hU (hf j)
    obtain ⟨b, hb⟩ := hU (hg j)
    change quad a = _ at ha
    change quad b = _ at hb
    exact factors_mem h2 (ha ▸ hf j) (hb ▸ hg j) (by rw [ha, hb, hv])
  have comb : ∀ w : Fin 3 → K, ∃ c : ι → K, ∀ i, ∑ j, c j * v j i = w i := fun w => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hN w)
    refine ⟨c, fun i => ?_⟩
    have : net (∑ j, c j • v j) = net w := by
      rw [← hc]; change netMap _ = _; simp only [map_sum, map_smul, ← hv]; rfl
    simpa using congrFun (net_injective this) i
  have nz : ∀ i, ∃ j, v j i ≠ 0 := fun i => by
    by_contra h0
    push Not at h0
    obtain ⟨c, hc⟩ := comb fun _ => 1
    simpa [h0] using hc i
  have hF : F ∈ U := (nz 0).elim fun j hj => (key j).2.1 hj
  have he : e ^ 2 ∈ U ∧ σ * e ∈ U := (nz 2).elim fun j hj => (key j).2.2 hj
  have ht : t ^ 2 ∈ U := by
    obtain ⟨c, hc⟩ := comb ![0, 1, 0]
    have h0 := congrArg (C : K →+* A K) (hc 0)
    have h1 := congrArg (C : K →+* A K) (hc 1)
    simp only [map_sum, map_mul, Matrix.cons_val, map_zero, map_one] at h0 h1
    convert U.sum_mem fun j (_ : j ∈ Finset.univ) => U.smul_mem (c j) (key j).1 using 1
    simp only [smul_eq_C_mul, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, h0, h1]
    ring
  have hte : t * e ∈ U := by
    rw [← Submodule.smul_mem_iff _ h2]
    convert U.sub_mem (U.sub_mem (U.sub_mem he.2 he.1) ht) hF using 1
    simp only [F, planeF, smul_eq_C_mul, map_ofNat]; ring
  rw [Submodule.span_le]
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [he.1, he.2, hte, ht]

omit h2 in
/-- Four multiples of squares do not span `roundOne`. -/
theorem not_squares {p : Fin 4 → A K} (h : Submodule.span K (Set.range p) = roundOne K) :
    ¬∀ i, ∃ (c : K) (r : A K), IsLin r ∧ p i = C c * r ^ 2 := fun hs => by
  have le : roundOne K ≤ Submodule.span K (Set.range ![(e ^ 2 : A K), t * e, t ^ 2]) := by
    rw [← h, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, _, ⟨x, y, z, rfl⟩, hp⟩ := hs i
    have hq : p i = quad ![c * x ^ 2, 2 * c * x * y, 2 * c * x * z, c * y ^ 2, 2 * c * y * z, c * z ^ 2] := by
      simp only [hp, quad, Matrix.cons_val, map_mul, map_pow, map_ofNat]; ring
    have hm : p i ∈ roundOne K := h ▸ Submodule.subset_span ⟨i, rfl⟩
    have ker : roundOne K ≤ LinearMap.ker (cf 2 0 0) := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl)
      · simpa [mono] using cf_mono (1 : K) 0 0 2 2 0 0
      · simpa [mono] using cf_mono (1 : K) 1 0 1 2 0 0
      · simpa [mono] using cf_mono (1 : K) 0 1 1 2 0 0
      · simpa [mono] using cf_mono (1 : K) 0 2 0 2 0 0
    have hx : c * x = 0 := by
      have := ker hm
      rw [LinearMap.mem_ker, hq, quad_eq] at this
      simp only [map_add, cf_mono] at this
      simpa using this
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨![c * z ^ 2, 2 * c * y * z, c * y ^ 2], ?_⟩
    have hx' := congrArg (C : K →+* A K) hx
    simp only [map_mul, map_zero] at hx'
    simp only [hp, Fin.sum_univ_three, Matrix.cons_val, smul_eq_C_mul, map_mul, map_pow, map_ofNat]
    linear_combination (-(C x * σ ^ 2) - 2 * C y * σ * t - 2 * C z * σ * e : A K) * hx'
  have : FiniteDimensional K (Submodule.span K (Set.range ![(e ^ 2 : A K), t * e, t ^ 2])) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have := four_le_finrank_roundOne.trans ((Submodule.finrank_mono le).trans (finrank_range_le_card _))
  simp at this

/-! ## A second round of any width -/

/-- A linear form, its value, and the line through `q` in the direction `p`. -/
noncomputable def lin (a : Fin 3 → K) : A K := C (a 0) * σ + C (a 1) * t + C (a 2) * e
def dot (a p : Fin 3 → K) : K := a 0 * p 0 + a 1 * p 1 + a 2 * p 2
noncomputable def ρ (p q : Fin 3 → K) : A K →ₐ[K] Polynomial K :=
  aeval fun j => Polynomial.C (q j) + Polynomial.C (p j) * Polynomial.X
def cr (a b : Fin 3 → K) : Fin 3 → K := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

omit h2 in
theorem odd_zero {u v : K} {f g : Polynomial K} (h : f = g)
    (e' : f - g = Polynomial.C u * Polynomial.X ^ 3 + Polynomial.C v * Polynomial.X) : u = 0 ∧ v = 0 := by
  rw [h, sub_self] at e'
  exact ⟨by simpa using (congrArg (fun p => p.coeff 3) e').symm, by simpa using (congrArg (fun p => p.coeff 1) e').symm⟩

/-- If each of four lines passes through `p` or `q`, their squares do not tell `q + s p` from `q - s p`. For `e³ σ` this puts
`p` and `q` on a line with the point `e = σ = 0`, and the three diagonals of four lines do not meet in a point, unless three of
the lines do (`last`). -/
theorem not_mul_squares {l : Fin 4 → Fin 3 → K} {c : Fin 4 → K} {U : Submodule K (A K)}
    (hU : U ≤ Submodule.span K (Set.range fun i => C (c i) * lin (l i) ^ 2)) (hσ : e ^ 3 * σ ∈ U * U)
    (hF : F ^ 2 ∈ U * U) (hH : t ^ 2 * F ∈ U * U) : False := by
  have h4 : (4 : K) ≠ 0 := by simpa [show (4 : K) = 2 * 2 by norm_num] using h2
  have h8 : (8 : K) ≠ 0 := by simpa [show (8 : K) = 2 * 4 by norm_num] using ⟨h2, h4⟩
  have inv : ∀ p q, (∀ i, dot (l i) p = 0 ∨ dot (l i) q = 0) → ∀ G ∈ U * U, ρ p q G = ρ (-p) q G := fun p q h G hG => by
    have one : ∀ u ∈ U, ρ p q u = ρ (-p) q u := fun u hu => by
      refine (Submodule.span_le (p := LinearMap.eqLocus (ρ p q).toLinearMap (ρ (-p) q).toLinearMap)).2 ?_ (hU hu)
      rintro _ ⟨i, rfl⟩
      have v : ∀ p, ρ p q (lin (l i)) = Polynomial.C (dot (l i) q) + Polynomial.C (dot (l i) p) * Polynomial.X :=
        fun p => by simp [ρ, lin, dot]; ring
      have n : dot (l i) (-p) = -dot (l i) p := by simp [dot]; ring
      change ρ p q _ = ρ (-p) q _
      simp only [map_mul, map_pow, v, n, algHom_C]
      rcases h i with h | h <;> simp [h]
    refine Submodule.mul_induction_on hG (fun u hu v hv => ?_) fun u v hu hv => ?_
    · rw [map_mul, map_mul, one u hu, one v hv]
    · rw [map_add, map_add, hu, hv]
  have det : ∀ p q, (∀ i, dot (l i) p = 0 ∨ dot (l i) q = 0) → p 2 * q 0 - q 2 * p 0 = 0 := fun p q h => by
    obtain ⟨u, v⟩ := odd_zero (inv p q h _ hσ) (u := 2 * (p 2 ^ 2 * (p 2 * q 0 + 3 * q 2 * p 0)))
      (v := 2 * (q 2 ^ 2 * (q 2 * p 0 + 3 * p 2 * q 0))) (by simp [ρ, map_ofNat]; ring)
    simp only [mul_eq_zero, h2, false_or, pow_eq_zero_iff two_ne_zero] at u v
    rcases u with u | u <;> rcases v with v | v
    · simp [u, v]
    · rw [u] at v ⊢; linear_combination -v
    · rw [v] at u ⊢; linear_combination u
    · exact mul_left_cancel₀ h2 (by linear_combination v - u)
  -- on the line `σ = 0` through `(0, 1, 0)`
  have axis : ∀ {s y z : K}, s ≠ 0 → z ≠ 0 → ¬∀ i, dot (l i) ![0, s, 0] = 0 ∨ dot (l i) ![0, y, z] = 0 :=
    fun {s y z} s0 z0 h => by
      have u := (odd_zero (inv _ _ h _ hF) (u := 8 * ((z + y) * s ^ 3)) (v := 8 * ((z + y) ^ 3 * s))
        (by simp [ρ, F, planeF, map_ofNat]; ring)).1
      have v := (odd_zero (inv _ _ h _ hH) (u := -(4 * ((z + 2 * y) * s ^ 3)))
        (v := -(4 * (y * (z + y) * (z + 2 * y) * s))) (by simp [ρ, F, planeF, map_ofNat]; ring)).1
      simp only [neg_eq_zero, mul_eq_zero, h4, h8, false_or, pow_eq_zero_iff three_ne_zero, s0, or_false] at u v
      exact z0 (by linear_combination 2 * u - v)
  have last : ∀ a b c d : Fin 3 → K, (∀ i, l i = a ∨ l i = b ∨ l i = c ∨ l i = d) → dot a (cr b c) * d 1 = 0 →
      d 1 = 0 := fun a b c d hl h => by
    by_contra d0
    have hD := (mul_eq_zero.1 h).resolve_right d0
    obtain ⟨p, p0, hp⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of ![a, b, c])).2 (by
      rw [Matrix.det_fin_three]; simp only [dot, cr, Matrix.cons_val, Matrix.of_apply] at hD ⊢; linear_combination hD)
    have hp' := fun i => congrFun hp i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply] at hp'
    have k : ∀ q, dot d q = 0 → ∀ i, dot (l i) p = 0 ∨ dot (l i) q = 0 := fun q hq i => by
      rcases hl i with h | h | h | h <;> rw [h]
      exacts [.inl (hp' 0), .inl (hp' 1), .inl (hp' 2), .inr hq]
    have k₂ := k ![0, -d 2, d 1] (by simp [dot]; ring)
    have e₂ : p 2 = 0 := by simpa [d0] using det p _ (k ![d 1, -d 0, 0] (by simp [dot]; ring))
    have e₀ : p 0 = 0 := by simpa [d0] using det p _ k₂
    have ep : p = ![0, p 1, 0] := by funext i; fin_cases i <;> simp [e₀, e₂]
    exact axis (fun h => p0 (by rw [ep, h]; simp)) d0 (ep ▸ k₂)
  have dd : ∀ i j k m : Fin 4, (∀ s, s = i ∨ s = j ∨ s = k ∨ s = m) →
      cr (l i) (l j) 2 * cr (l k) (l m) 0 - cr (l k) (l m) 2 * cr (l i) (l j) 0 = 0 := fun i j k m h =>
    det _ _ fun s => by
      rcases h s with rfl | rfl | rfl | rfl
      exacts [.inl (by simp [dot, cr]; ring), .inl (by simp [dot, cr]; ring), .inr (by simp [dot, cr]; ring),
        .inr (by simp [dot, cr]; ring)]
  have d₁ := dd 0 1 2 3 (by decide)
  have d₂ := dd 0 2 1 3 (by decide)
  have d₃ := dd 0 3 1 2 (by decide)
  simp only [cr, Matrix.cons_val] at d₁ d₂ d₃
  have all : ∀ a b c d : Fin 4, (∀ s, s = a ∨ s = b ∨ s = c ∨ s = d) →
      ∀ i, l i = l a ∨ l i = l b ∨ l i = l c ∨ l i = l d := fun a b c d h i => by
    rcases h i with rfl | rfl | rfl | rfl <;> simp
  have t₃ := last _ _ _ _ (all 0 1 2 3 (by decide)) (mul_left_cancel₀ h2 (by
    simp only [dot, cr, Matrix.cons_val]; linear_combination -d₁ + d₂ + d₃))
  have t₂ := last _ _ _ _ (all 0 1 3 2 (by decide)) (mul_left_cancel₀ h2 (by
    simp only [dot, cr, Matrix.cons_val]; linear_combination d₁ + d₂ + d₃))
  have t₁ := last _ _ _ _ (all 0 2 3 1 (by decide)) (mul_left_cancel₀ h2 (by
    simp only [dot, cr, Matrix.cons_val]; linear_combination d₁ + d₂ - d₃))
  have t₀ := last _ _ _ _ (all 1 2 3 0 (by decide)) (mul_left_cancel₀ h2 (by
    simp only [dot, cr, Matrix.cons_val]; linear_combination -d₁ + d₂ - d₃))
  refine axis (s := 1) (y := 0) (z := 1) one_ne_zero one_ne_zero fun i => .inl ?_
  fin_cases i <;> simp [dot, t₀, t₁, t₂, t₃]

end Three

/-! ## Two rounds of four products -/

local notation "σ" => (X 0 : B _)
local notation "t" => (X 1 : B _)
local notation "e" => (X 2 : B _)
local notation "η" => (X 3 : B _)

/-- The part of degree `d` of a value at `η = 0`. -/
noncomputable def part (d : ℕ) : B K →ₗ[K] A K where
  toFun f := (gr (substZ 0 f)).coeff d
  map_add' f g := by simp
  map_smul' c f := by simp [smul_eq_C_mul, substZ]

/-- A program of two rounds of products from `σ, t, e, η`: the factors of round 1 (`p`) are combinations of `1` and
the inputs, those of round 2 (`q`) also of round 1; `V` is the space of what is known at the end. -/
structure TwoRounds {n₁ n₂ : ℕ} (p : Fin n₁ → B K) (q : Fin n₂ → B K) (V : Submodule K (B K)) : Prop where
  one : ∀ i, ∃ f ∈ inputs K (Fin 4), ∃ g ∈ inputs K (Fin 4), p i = f * g
  two : ∀ j, ∃ f ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p),
    ∃ g ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p), q j = f * g
  known : V = inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ⊔ Submodule.span K (Set.range q)

/-- The results `σ', t', e', η'` of a doubling in the slope plane are known. -/
def Doubles (V : Submodule K (B K)) : Prop :=
  e ^ 3 * σ ∈ V ∧ planeF σ t e ^ 2 ∈ V ∧ t ^ 2 * planeF σ t e - planeF σ t e ^ 2 - e ^ 3 * σ ∈ V ∧
    η * planeF σ t e ∈ V

theorem gr_input {f : B K} (h : f ∈ inputs K (Fin 4)) :
    ∃ c r, IsLin r ∧ gr (substZ 0 f) = Polynomial.C (C c) + Polynomial.C r * Polynomial.X := by
  refine gr_inputs ?_
  rcases remove_Z (K := K) .base with ⟨V, hV, hm⟩ | ⟨_, _, j, _, h, _⟩
  · obtain ⟨v, hv, c, rfl⟩ := hm f h
    rw [map_add, map_smul, substZ_incl, substZ_z, smul_zero, add_zero]
    exact hV.zero_inv ▸ hv
  · omega

theorem gr_product {f g : B K} (hf : f ∈ inputs K (Fin 4)) (hg : g ∈ inputs K (Fin 4)) :
    (gr (substZ 0 (f * g))).natDegree ≤ 2 ∧ ∃ r s, IsLin r ∧ IsLin s ∧ part 2 (f * g) = r * s ∧
      (f = g → r = s) := by
  obtain ⟨c, r, hr, ef⟩ := gr_input hf
  obtain ⟨d, s, hs, eg⟩ := gr_input hg
  have : gr (substZ 0 (f * g)) = Polynomial.C (r * s) * Polynomial.X ^ 2
      + Polynomial.C (C c * s + C d * r) * Polynomial.X + Polynomial.C (C c * C d) := by
    rw [map_mul, map_mul, ef, eg]; simp only [map_add, map_mul]; ring
  refine ⟨this ▸ Polynomial.natDegree_quadratic_le, r, s, hr, hs, ?_, fun h => ?_⟩
  · change (gr (substZ 0 (f * g))).coeff 2 = _
    rw [this]; simp [-map_mul, -map_add]
  · subst h
    simpa [Polynomial.coeff_C] using congrArg (fun p => p.coeff 1) (ef.symm.trans eg)

theorem mul_mem_quads {r s : A K} (hr : IsLin r) (hs : IsLin s) : r * s ∈ quads K := by
  obtain ⟨a, b, c, rfl⟩ := hr
  obtain ⟨a', b', c', rfl⟩ := hs
  refine ⟨![a * a', a * b' + b * a', a * c' + c * a', b * b', b * c' + c * b', c * c'], ?_⟩
  change quad _ = _
  simp only [quad, Matrix.cons_val, map_add, map_mul]; ring

theorem low_round {ι : Type*} [Fintype ι] {p : ι → B K}
    (h₁ : ∀ i, ∃ f ∈ inputs K (Fin 4), ∃ g ∈ inputs K (Fin 4), p i = f * g) {f : B K}
    (hf : f ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p)) : (gr (substZ 0 f)).natDegree ≤ 2 ∧
      part 2 f ∈ Submodule.span K (Set.range fun i => part 2 (p i)) := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, r, -, ev⟩ := gr_input hv
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  constructor
  · rw [map_add, map_add, ev, map_sum, map_sum]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by compute_degree!) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    obtain ⟨f, hf, g, hg, ee⟩ := h₁ i
    rw [map_smul, gr_smul, ee]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (gr_product hf hg).1
  · have : part 2 v = 0 := by
      change (gr (substZ 0 v)).coeff 2 = 0
      simp [ev]
    rw [map_add, this, zero_add, map_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem gr_F : gr (substZ 0 (planeF σ t e : B K)) = Polynomial.C F * Polynomial.X ^ 2 := by
  simp only [F, planeF, map_sub, map_mul, map_add, map_pow, substZ_x, substZ_n, substZ_l, gr_X]; ring

variable (h2 : (2 : K) ≠ 0) {p q : Fin 4 → B K} {V : Submodule K (B K)}
include h2

/-- STATUS: Over any field of characteristic not 2, in a program of two rounds of four multiplications that doubles in the
slope plane from free `σ, t, e, η`, the quadratic parts of round 1 at `η = 0` span `⟨e², σ e, t e, t²⟩`. -/
theorem round_one_span (h : TwoRounds p q V) (hd : Doubles V) :
    Submodule.span K (Set.range fun i => part 2 (p i)) = roundOne K := by
  obtain ⟨h₁, h₂, rfl⟩ := h
  obtain ⟨hσ, ht, he, hη⟩ := hd
  set V₁ := inputs K (Fin 4) ⊔ Submodule.span K (Set.range p)
  set U := Submodule.span K (Set.range fun i => part 2 (p i))
  have low : ∀ f ∈ V₁, (gr (substZ 0 f)).natDegree ≤ 2 ∧ part 2 f ∈ U := fun f hf => low_round h₁ hf
  choose f hf g hg hq using h₂
  have four : ∀ j, part 4 (q j) = part 2 (f j) * part 2 (g j) := fun j => by
    change (gr (substZ 0 (q j))).coeff (2 + 2) = _
    rw [hq, map_mul, map_mul]
    exact Polynomial.coeff_mul_add_eq_of_natDegree_le (low _ (hf j)).1 (low _ (hg j)).1
  have top : ∀ y ∈ V₁ ⊔ Submodule.span K (Set.range q), ∃ v ∈ V₁, ∃ c : Fin 4 → K, y = v + ∑ j, c j • q j ∧
      part 4 y = ∑ j, c j • (part 2 (f j) * part 2 (g j)) := fun y hy => by
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
    have : part 4 v = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt ((low v hv).1.trans_lt (by norm_num))
    exact ⟨v, hv, c, rfl, by simp [this, four]⟩
  have grF := gr_F (K := K)
  have mem : ∀ {y}, y ∈ V₁ ⊔ Submodule.span K (Set.range q) → ∀ {z : A K},
      gr (substZ 0 y) = Polynomial.C z * Polynomial.X ^ 4 →
      z ∈ Submodule.span K (Set.range fun j => part 2 (f j) * part 2 (g j)) := fun hy z ee => by
    obtain ⟨-, -, c, -, hc⟩ := top _ hy
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨c, hc.symm.trans ?_⟩
    change (gr (substZ 0 _)).coeff 4 = z
    rw [ee]; simp
  have mσ := mem hσ (z := X 2 ^ 3 * X 0) (by
    simp only [map_mul, map_pow, substZ_x, substZ_l, gr_X]; ring)
  have mt := mem ht (z := F ^ 2) (by simp only [map_pow, grF]; ring)
  have mH := mem (add_mem (add_mem he ht) hσ) (z := X 1 ^ 2 * F) (by
    simp only [sub_sub, add_assoc, sub_add_cancel, map_mul, map_pow, grF, substZ_n, gr_X]; ring)
  -- the result `η F` makes the four parts of degree four dependent
  have dep : ¬LinearIndependent K fun j => part 2 (f j) * part 2 (g j) := fun li => by
    obtain ⟨v, hv, c, ey, hc⟩ := top _ hη
    have z : part 4 (η * planeF σ t e : B K) = 0 := by
      change (gr (substZ 0 _)).coeff 4 = 0
      simp [substZ_z]
    have c0 := Fintype.linearIndependent_iff.1 li c (hc.symm.trans z)
    simp only [c0, zero_smul, Finset.sum_const_zero, add_zero] at ey
    have deg : ∀ f ∈ V₁, f.totalDegree ≤ 2 := fun f hf => by
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hf
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_inputs v hv).trans one_le_two) ?_)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_smul_le _ _).trans ?_)
      obtain ⟨f, hf, g, hg, ee⟩ := h₁ i
      exact ee ▸ (totalDegree_mul f g).trans (add_le_add (totalDegree_inputs f hf) (totalDegree_inputs g hg))
    have d₁ := deg _ (ey ▸ hv)
    have hF : (planeF σ t e : B K) ≠ 0 := fun h0 => F_ne_zero (K := K) (by
      simpa [h0] using (congrArg (fun p => p.coeff 2) grF).symm)
    have d₂ := (natDegree_substZ_le 0 (planeF σ t e : B K))
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) hF, totalDegree_X] at d₁
    rw [C_0, grF, Polynomial.natDegree_C_mul_X_pow 2 _ F_ne_zero] at d₂
    omega
  have h3 : Module.finrank K (Submodule.span K (Set.range fun j => part 2 (f j) * part 2 (g j))) ≤ 3 := by
    have h4 := finrank_range_le_card (R := K) fun j => part 2 (f j) * part 2 (g j)
    rw [linearIndependent_iff_card_eq_finrank_span] at dep
    simp only [Set.finrank, Fintype.card_fin] at h4 dep
    omega
  have hU : U ≤ quads K := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, g, hg, ee⟩ := h₁ i
    obtain ⟨-, r, s, hr, hs, ee', -⟩ := gr_product hf hg
    simpa [ee, ee'] using mul_mem_quads hr hs)
  have le := roundOne_le h2 hU (fun j => (low _ (hf j)).2) (fun j => (low _ (hg j)).2) h3 fun v => by
    simp only [net, ← smul_eq_C_mul]
    exact add_mem (add_mem (Submodule.smul_mem _ _ mt) (Submodule.smul_mem _ _ mH)) (Submodule.smul_mem _ _ mσ)
  have : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range _)
  exact (Submodule.eq_of_le_of_finrank_le le ((finrank_range_le_card _).trans
    (by simpa using four_le_finrank_roundOne))).symm

/-- STATUS: Over any field of characteristic not 2, in two rounds of four multiplications from free `σ, t, e, η` to `σ', t', e', η'`, at
most three products of round 1 are squares, or constant multiples of squares. -/
theorem not_four_squares (h : TwoRounds p q V) (hd : Doubles V) :
    ¬∀ i, ∃ (c : K), ∃ f ∈ inputs K (Fin 4), p i = c • f ^ 2 := fun hs =>
  not_squares (round_one_span h2 h hd) fun i => by
    obtain ⟨c, f, hf, ee⟩ := hs i
    obtain ⟨-, r, s, hr, -, ee', h⟩ := gr_product hf hf
    exact ⟨c, r, hr, by rw [ee, map_smul, pow_two, ee', ← h rfl, smul_eq_C_mul, pow_two]⟩

/-- STATUS: Over any field of characteristic not 2, after four squares in round 1 from free `σ, t, e, η`, the results `σ', t', e'` of
the slope plane are not all sums of products of two known values: a round 2 of any width does not do. -/
theorem not_four_squares_wide {c : Fin 4 → K} {f : Fin 4 → B K} (hf : ∀ i, f i ∈ inputs K (Fin 4))
    (hV : V = inputs K (Fin 4) ⊔ Submodule.span K (Set.range fun i => c i • f i ^ 2)) :
    ¬(e ^ 3 * σ ∈ V * V ∧ planeF σ t e ^ 2 ∈ V * V ∧
      t ^ 2 * planeF σ t e - planeF σ t e ^ 2 - e ^ 3 * σ ∈ V * V) := fun ⟨hσ, ht, he⟩ => by
  have low := fun g (hg : g ∈ V) => low_round (p := fun i => c i • f i ^ 2) (fun i =>
    ⟨c i • f i, Submodule.smul_mem _ _ (hf i), f i, hf i, by rw [pow_two, smul_mul_assoc]⟩) (hV ▸ hg)
  set U := Submodule.span K (Set.range fun i => part 2 (c i • f i ^ 2))
  have mem : ∀ {y}, y ∈ V * V → ∀ {z : A K}, gr (substZ 0 y) = Polynomial.C z * Polynomial.X ^ 4 → z ∈ U * U :=
    fun {y} hy z ee => by
      have : part 4 y ∈ U * U := by
        clear ee
        refine Submodule.mul_induction_on hy (fun u hu v hv => ?_) fun u v hu hv => map_add (part 4) u v ▸ add_mem hu hv
        have : part 4 (u * v) = part 2 u * part 2 v := by
          change (gr (substZ 0 (u * v))).coeff (2 + 2) = _
          rw [map_mul, map_mul]
          exact Polynomial.coeff_mul_add_eq_of_natDegree_le (low _ hu).1 (low _ hv).1
        exact this ▸ Submodule.mul_mem_mul (low _ hu).2 (low _ hv).2
      change (gr (substZ 0 y)).coeff 4 ∈ _ at this
      simpa [ee] using this
  have hl : ∀ i, ∃ a, part 2 (c i • f i ^ 2) = C (c i) * lin a ^ 2 := fun i => by
    obtain ⟨-, _, s, ⟨a₀, a₁, a₂, rfl⟩, -, ee, h⟩ := gr_product (hf i) (hf i)
    exact ⟨![a₀, a₁, a₂], by rw [map_smul, pow_two, ee, ← h rfl, smul_eq_C_mul, pow_two]; rfl⟩
  choose l hl using hl
  exact not_mul_squares h2 (l := l) (c := c) (U := U) (by simp only [U, hl, le_refl])
    (mem hσ (by simp only [map_mul, map_pow, substZ_x, substZ_l, gr_X]; ring))
    (mem ht (by simp only [map_pow, gr_F]; ring))
    (mem (add_mem (add_mem he ht) hσ) (by
      simp only [sub_sub, add_assoc, sub_add_cancel, map_mul, map_pow, gr_F, substZ_n, gr_X]; ring))

/-- STATUS: After the five squares `e², t², (e + t)², σ², (σ + e)²` in round 1, `σ', t', e'` are sums of products of two known
values. -/
theorem five_squares (hV : V = inputs K (Fin 4) ⊔
    Submodule.span K (Set.range ![e ^ 2, t ^ 2, (e + t) ^ 2, σ ^ 2, (σ + e) ^ 2])) :
    e ^ 3 * σ ∈ V * V ∧ planeF σ t e ^ 2 ∈ V * V ∧ t ^ 2 * planeF σ t e - planeF σ t e ^ 2 - e ^ 3 * σ ∈ V * V := by
  have m := fun i => (hV ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩) :
    ![e ^ 2, t ^ 2, (e + t) ^ 2, σ ^ 2, (σ + e) ^ 2] i ∈ V)
  have G : σ * e ∈ V := (V.smul_mem_iff h2).1 (by
    convert sub_mem (sub_mem (m 4) (m 3)) (m 0) using 1
    simp only [Matrix.cons_val, smul_eq_C_mul, map_ofNat]; ring)
  have hF : planeF σ t e ∈ V := sub_mem G (m 2)
  have a : e ^ 3 * σ ∈ V * V := by
    convert Submodule.mul_mem_mul (m 0) G using 1
    simp only [Matrix.cons_val]; ring
  have b := pow_two (planeF σ t e : B K) ▸ Submodule.mul_mem_mul hF hF
  exact ⟨a, b, sub_mem (sub_mem (Submodule.mul_mem_mul (m 1) hF) b) a⟩

omit h2 in
/-- STATUS: Two rounds of four multiplications from `σ, t, e, η` to `σ', t', e', η'` exist, with three squares in round 1. -/
theorem plane_twoRounds : ∃ (q : Fin 4 → B K) (V : Submodule K (B K)),
    TwoRounds ![σ * e, (e + t) ^ 2, t ^ 2, e ^ 2] q V ∧ Doubles V := by
  set p : Fin 4 → B K := ![σ * e, (e + t) ^ 2, t ^ 2, e ^ 2]
  have hp : ∀ i, p i ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hF : planeF σ t e ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) := sub_mem (hp 0) (hp 1)
  let q : Fin 4 → B K := ![planeF σ t e * planeF σ t e, t ^ 2 * planeF σ t e, e ^ 2 * (σ * e), η * planeF σ t e]
  have hq : ∀ j, q j ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ⊔ Submodule.span K (Set.range q) :=
    fun j => Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  have hσ : (e ^ 3 * σ : B K) = q 2 := by simp only [q, Matrix.cons_val]; ring
  have ht : (planeF σ t e ^ 2 : B K) = q 0 := pow_two _
  refine ⟨q, _, ⟨fun i => ?_, fun j => ?_, rfl⟩, hσ ▸ hq 2, ht ▸ hq 0,
    sub_mem (sub_mem (hq 1) (ht ▸ hq 0)) (hσ ▸ hq 2), hq 3⟩
  · have x := fun i : Fin 4 => X_mem_inputs (K := K) i
    fin_cases i
    exacts [⟨_, x 0, _, x 2, rfl⟩, ⟨_, add_mem (x 2) (x 1), _, add_mem (x 2) (x 1), pow_two _⟩,
      ⟨_, x 1, _, x 1, pow_two _⟩, ⟨_, x 2, _, x 2, pow_two _⟩]
  · fin_cases j
    exacts [⟨_, hF, _, hF, rfl⟩, ⟨_, hp 2, _, hF, rfl⟩, ⟨_, hp 3, _, hp 0, rfl⟩,
      ⟨_, Submodule.mem_sup_left (X_mem_inputs 3), _, hF, rfl⟩]

omit h2 in
/-- STATUS: The results named in `Doubles` are those of the catalogue's formula `plane-dbl-4m4s`. -/
theorem plane_prog : Formulas.plane_dbl_4m4s.prog.eval [(e : B K), t, σ, η] =
    [t ^ 2 * planeF σ t e - planeF σ t e ^ 2 - e ^ 3 * σ, planeF σ t e ^ 2, e ^ 3 * σ, η * planeF σ t e,
      planeF σ t e] := by
  generalize (σ : B K) = s, (t : B K) = u, (e : B K) = v, (η : B K) = w
  simp [Formulas.plane_dbl_4m4s.prog, Slp.eval, Slp.runLines, Expr.eval, planeF]
  refine ⟨?_, ?_, ?_, .inl ?_, ?_⟩ <;> ring

end NistP.LowerBound.FourSquares
