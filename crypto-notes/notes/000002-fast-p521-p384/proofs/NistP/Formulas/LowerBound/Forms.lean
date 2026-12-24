import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Forms in `X, N, L`: the algebraic core of the lower bound

Two products give, modulo `1` and the inputs, a quadratic form `q = l₁ l₂` and a polynomial with
homogeneous parts `w` (a quadratic form), `q s` and `κ q²`, with `s` linear (`Shape`). An `El` lists the homogeneous
parts `a₀ .. a₄` of a linear combination of `1`, the inputs, these two products and
`X' = L² - 2 N² X`. The theorems of this file compare the homogeneous parts of `a b + v`, for three
such elements, with those of `N'`, of `L' + α N'` and of `u² X'`, and find a contradiction.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

/-- Polynomials in `X, N, L`. -/
abbrev A (K : Type*) [Field K] := MvPolynomial (Fin 3) K

local notation "x" => (X 0 : A _)
local notation "n" => (X 1 : A _)
local notation "l" => (X 2 : A _)

/-- The value at `X = a, N = b, L = c`. -/
noncomputable def ev (a b c : K) : A K →+* K := eval ![a, b, c]

theorem ev_C (a b c k : K) : ev a b c (C k) = k := by simp [ev]
theorem ev_x (a b c : K) : ev a b c x = a := by simp [ev]
theorem ev_n (a b c : K) : ev a b c n = b := by simp [ev]
theorem ev_l (a b c : K) : ev a b c l = c := by simp [ev]

/-- Evaluate a polynomial identity at a point. -/
local macro "at_pt " h:ident " := " e:term ", " a:term ", " b:term ", " c:term : tactic =>
  `(tactic| (have $h := congrArg (ev $a $b $c) $e
             simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero, map_one,
               ev_C, ev_x, ev_n, ev_l] at $h:ident))

/-- A linear form. -/
def IsLin (r : A K) : Prop := ∃ α β γ : K, r = C α * x + C β * n + C γ * l

theorem IsLin.homogeneous {r : A K} (h : IsLin r) : r.IsHomogeneous 1 := by
  obtain ⟨α, β, γ, rfl⟩ := h
  exact (((isHomogeneous_X K _).C_mul _).add ((isHomogeneous_X K _).C_mul _)).add
    ((isHomogeneous_X K _).C_mul _)

theorem IsLin.zero : IsLin (0 : A K) := ⟨0, 0, 0, by simp⟩

theorem IsLin.add {r s : A K} (hr : IsLin r) (hs : IsLin s) : IsLin (r + s) := by
  obtain ⟨α, β, γ, rfl⟩ := hr
  obtain ⟨α', β', γ', rfl⟩ := hs
  exact ⟨α + α', β + β', γ + γ', by simp only [map_add]; ring⟩

theorem IsLin.C_mul {r : A K} (hr : IsLin r) (c : K) : IsLin (C c * r) := by
  obtain ⟨α, β, γ, rfl⟩ := hr
  exact ⟨c * α, c * β, c * γ, by simp only [map_mul]; ring⟩

theorem IsLin.X (i : Fin 3) : IsLin (X i : A K) := by
  fin_cases i
  · exact ⟨1, 0, 0, by simp⟩
  · exact ⟨0, 1, 0, by simp⟩
  · exact ⟨0, 0, 1, by simp⟩

theorem n_ne : (n : A K) ≠ 0 := X_ne_zero _
theorem x_ne : (x : A K) ≠ 0 := X_ne_zero _
theorem n_prime : Prime (n : A K) := X_prime

theorem ev_of_n_dvd {f : A K} (h : n ∣ f) (a c : K) : ev a 0 c f = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [map_mul, ev_n, zero_mul]

theorem IsLin.of_n_dvd {r : A K} (hr : IsLin r) (h : n ∣ r) : ∃ β : K, r = C β * n := by
  obtain ⟨α, β, γ, rfl⟩ := hr
  have h1 := ev_of_n_dvd h 1 0
  have h2 := ev_of_n_dvd h 0 1
  simp only [map_add, map_mul, ev_C, ev_x, ev_n, ev_l] at h1 h2
  have hα : α = 0 := by linear_combination h1
  have hγ : γ = 0 := by linear_combination h2
  exact ⟨β, by simp [hα, hγ]⟩

/-- A linear form without a zero on a line `X = a, N = b` does not contain `L`. -/
theorem IsLin.no_l {r : A K} (hr : IsLin r) (a b : K) (h : ∀ t, ev a b t r ≠ 0) :
    ∃ α β : K, r = C α * x + C β * n := by
  obtain ⟨α, β, γ, rfl⟩ := hr
  by_cases hγ : γ = 0
  · exact ⟨α, β, by simp [hγ]⟩
  · refine absurd ?_ (h (-(α * a + β * b) / γ))
    simp only [map_add, map_mul, ev_C, ev_x, ev_n, ev_l]
    field_simp
    ring

/-- The only linear divisor of `N² (N² - 6 L X)` is `N`. -/
theorem IsLin.dvd_N4 {r y : A K} (hr : IsLin r) (h : r * y = n ^ 2 * (n ^ 2 - 6 * l * x)) :
    ∃ β : K, r = C β * n := by
  obtain ⟨α, β, rfl⟩ := hr.no_l 0 1 fun t ht => by
    at_pt e := h, 0, 1, t
    rw [ht] at e
    exact one_ne_zero (by linear_combination -e)
  by_cases hα : α = 0
  · exact ⟨β, by simp [hα]⟩
  · at_pt e := h, (-β / α), 1, 0
    have : α * (-β / α) + β * 1 = 0 := by field_simp; ring
    rw [this] at e
    exact absurd (by linear_combination -e) (one_ne_zero (α := K))

/-- What two products give. The last field says: if `κ = 0` and `s ≠ 0` lies in the ideal `(X, N)`,
so does `w` (then the second product is `(q + m) s` and `w = m s`). -/
structure Shape (K : Type*) [Field K] where
  l₁ : A K
  l₂ : A K
  s : A K
  w : A K
  κ : K
  h₁ : IsLin l₁
  h₂ : IsLin l₂
  hs : IsLin s
  hw : w.IsHomogeneous 2
  hsw : κ = 0 → s ≠ 0 → ev 0 0 1 s = 0 → ev 0 0 1 w = 0

/-- The first product. -/
noncomputable def Shape.q (S : Shape K) : A K := S.l₁ * S.l₂

/-- A linear combination of `1`, the inputs, the first two products and `X'`. -/
structure El (K : Type*) [Field K] where
  c : K
  a₁ : A K
  h₁ : IsLin a₁
  la : K
  μ : K
  ν : K

noncomputable def El.a₀ (e : El K) : A K := C e.c
noncomputable def El.a₂ (S : Shape K) (e : El K) : A K :=
  C e.la * S.q + C e.μ * S.w + C e.ν * l ^ 2
noncomputable def El.a₃ (S : Shape K) (e : El K) : A K :=
  C e.μ * (S.q * S.s) - 2 * C e.ν * (n ^ 2 * x)
noncomputable def El.a₄ (S : Shape K) (e : El K) : A K := C e.μ * (C S.κ * S.q ^ 2)

theorem El.a₂_homogeneous (S : Shape K) (e : El K) : (e.a₂ S).IsHomogeneous 2 :=
  (((S.h₁.homogeneous.mul S.h₂.homogeneous).C_mul _).add (S.hw.C_mul _)).add
    (((isHomogeneous_X K _).pow 2).C_mul _)

theorem El.ν_eq_zero (h2 : (2 : K) ≠ 0) {S : Shape K} {e : El K} (h : e.a₃ S = 0) (hμ : e.μ = 0) :
    e.ν = 0 := by
  rw [El.a₃, hμ] at h
  at_pt e := h, 1, 1, 0
  exact (mul_eq_zero.1 (by linear_combination -e)).resolve_left h2

theorem El.μ_eq_zero {S : Shape K} {a b : El K} (ha : a.a₄ S = 0) (hb : b.a₄ S ≠ 0) : a.μ = 0 := by
  rcases mul_eq_zero.1 ha with h | h
  · exact C_eq_zero.1 h
  · exact absurd (by rw [El.a₄, h, mul_zero]) hb

theorem El.ev_a₃ (S : Shape K) (e : El K) (b c : K) :
    ev 0 b c (e.a₃ S) = e.μ * ev 0 b c (S.q * S.s) := by
  simp only [El.a₃, map_sub, map_mul, map_pow, map_ofNat, ev_C, ev_x, ev_n]; ring

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- `N² (N² - 6 L X)` is not a multiple of the square of a product of two linear forms. -/
theorem not_sq (S : Shape K) (c : K) : C c * S.q ^ 2 ≠ n ^ 2 * (n ^ 2 - 6 * l * x) := by
  intro h
  obtain ⟨β₁, e₁⟩ := S.h₁.dvd_N4 (y := C c * S.l₁ * S.l₂ ^ 2) (by rw [← h, Shape.q]; ring)
  obtain ⟨β₂, e₂⟩ := S.h₂.dvd_N4 (y := C c * S.l₂ * S.l₁ ^ 2) (by rw [← h, Shape.q]; ring)
  rw [Shape.q, e₁, e₂] at h
  at_pt p := h, 0, 1, 0
  at_pt p' := h, 1, 1, 1
  exact mul_ne_zero h2 h3 (by linear_combination p' - p)

omit h2 h3 in
/-- Two quadratic forms whose product is `N² (N² - 6 L X)` both lie in the ideal `(X, N)`. -/
theorem quad_factor {a b : A K} (ha : a.IsHomogeneous 2)
    (h : a * b = n ^ 2 * (n ^ 2 - 6 * l * x)) : ev 0 0 1 b = 0 := by
  by_contra hb
  have hnb : ¬ n ∣ b := fun hd => hb (ev_of_n_dvd hd 0 1)
  obtain ⟨u, hu⟩ : n ^ 2 ∣ a := n_prime.pow_dvd_of_dvd_mul_right 2 hnb ⟨_, h⟩
  have hR : u * b = n ^ 2 - 6 * l * x :=
    mul_left_cancel₀ (pow_ne_zero 2 n_ne) (by rw [← h, hu]; ring)
  have hu0 : u ≠ 0 := by
    rintro rfl
    at_pt p := hR, 0, 1, 0
    exact one_ne_zero (by linear_combination -p)
  have hd := ha.totalDegree_le
  rw [hu, totalDegree_mul_of_isDomain (pow_ne_zero 2 n_ne) hu0, totalDegree_X_pow] at hd
  have hc : u = C (u.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (by omega)
  rw [hc] at hR hu0
  at_pt p := hR, 0, 0, 1
  have : u.coeff 0 = 0 := (mul_eq_zero.1 (by linear_combination p)).resolve_right hb
  exact hu0 (by rw [this, map_zero])

theorem no_N_aux (S : Shape K) (a b v : El K) (a4 : a.a₄ S = 0) (b4 : b.a₄ S = 0)
    (a3 : a.a₃ S = 0) (e5 : a.a₂ S * b.a₃ S = 0)
    (e4 : a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + v.a₄ S = n ^ 2 * (n ^ 2 - 6 * l * x))
    (e3 : a.a₂ S * b.a₁ + a.a₁ * b.a₂ S + a.a₀ * b.a₃ S + v.a₃ S = 2 * l ^ 3) : False := by
  -- if neither factor has more than `q` above degree one, degree four is a multiple of `q²`
  have sq : a.μ = 0 → b.μ = 0 → b.a₃ S = 0 → False := by
    intro ma mb b3
    refine not_sq h2 h3 S (a.la * b.la + v.μ * S.κ) ?_
    rw [← e4, b3]
    simp only [El.a₂, El.a₄, ma, mb, El.ν_eq_zero h2 a3 ma, El.ν_eq_zero h2 b3 mb, map_zero,
      map_add, map_mul]
    ring
  by_cases v4 : v.a₄ S = 0
  · by_cases b3 : b.a₃ S = 0
    · by_cases hq : ev 0 0 1 (S.q * S.s) = 0
      · have e : a.a₂ S * b.a₂ S = n ^ 2 * (n ^ 2 - 6 * l * x) := by
          rw [← e4, b3, v4]; ring
        have hb := quad_factor (a.a₂_homogeneous S) e
        have ha := quad_factor (b.a₂_homogeneous S) ((mul_comm _ _).trans e)
        at_pt p := e3, 0, 0, 1
        rw [ha, hb, El.ev_a₃, El.ev_a₃, hq] at p
        exact h2 (by linear_combination -p)
      · have m : ∀ e : El K, e.a₃ S = 0 → e.μ = 0 := fun e he => by
          have := e.ev_a₃ S 0 1
          rw [he, map_zero] at this
          exact (mul_eq_zero.1 this.symm).resolve_right hq
        exact sq (m a a3) (m b b3) b3
    · have a2 : a.a₂ S = 0 := (mul_eq_zero.1 e5).resolve_right b3
      have e : a.a₁ * b.a₃ S = n ^ 2 * (n ^ 2 - 6 * l * x) := by
        rw [← e4, a2, v4]; ring
      obtain ⟨β, hβ⟩ := a.h₁.dvd_N4 e
      have e' : C β * b.a₃ S = n * (n ^ 2 - 6 * l * x) :=
        mul_left_cancel₀ n_ne (by rw [hβ] at e; linear_combination e)
      at_pt p := e', 0, 1, 0
      at_pt p' := e', 0, 0, 1
      rw [El.ev_a₃] at p p'
      have hβ0 : β ≠ 0 := by
        rintro rfl
        exact one_ne_zero (by linear_combination -p)
      have hμ : b.μ ≠ 0 := by
        intro h0
        rw [h0] at p
        exact one_ne_zero (by linear_combination -p)
      have hq : ev 0 0 1 (S.q * S.s) = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 (by linear_combination p')).resolve_left hβ0)).resolve_left hμ
      rw [a2, hβ] at e3
      at_pt p3 := e3, 0, 0, 1
      rw [El.ev_a₃, El.ev_a₃, hq] at p3
      exact h2 (by linear_combination -p3)
  · have ma := El.μ_eq_zero a4 v4
    have mb := El.μ_eq_zero b4 v4
    by_cases b3 : b.a₃ S = 0
    · exact sq ma mb b3
    · have a2 : a.a₂ S = 0 := (mul_eq_zero.1 e5).resolve_right b3
      rw [a2] at e4 e3
      simp only [El.a₂, El.a₃, El.a₄, El.a₀, mb, Shape.q] at e4 e3
      obtain ⟨α₁, β₁, e₁⟩ := S.h₁.no_l 0 1 fun t ht => by
        at_pt p := e4, 0, 1, t
        rw [ht] at p
        exact one_ne_zero (by linear_combination -p)
      obtain ⟨α₂, β₂, e₂⟩ := S.h₂.no_l 0 1 fun t ht => by
        at_pt p := e4, 0, 1, t
        rw [ht] at p
        exact one_ne_zero (by linear_combination -p)
      obtain ⟨α, β, γ, e₀⟩ := a.h₁
      rw [e₁, e₂, e₀] at e4 e3
      at_pt p := e4, 1, 1, 0
      at_pt p' := e4, 1, 1, 1
      at_pt p3 := e3, 0, 0, 1
      -- degree four gives `γ ν = 3`, degree three `γ ν = 2`
      exact h2 (by linear_combination p' - p + 2 * p3)

theorem no_N_aux' (S : Shape K) (a b v : El K) (a4 : a.a₄ S = 0)
    (e7 : a.a₄ S * b.a₃ S + a.a₃ S * b.a₄ S = 0)
    (e6 : a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = 0)
    (e5 : a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S = 0)
    (e4 : a.a₄ S * b.a₀ + a.a₃ S * b.a₁ + a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + a.a₀ * b.a₄ S + v.a₄ S
      = n ^ 2 * (n ^ 2 - 6 * l * x))
    (e3 : a.a₃ S * b.a₀ + a.a₂ S * b.a₁ + a.a₁ * b.a₂ S + a.a₀ * b.a₃ S + v.a₃ S = 2 * l ^ 3) :
    False := by
  by_cases b4 : b.a₄ S = 0
  · rw [a4, b4] at e6 e5 e4
    rcases mul_eq_zero.1 (show a.a₃ S * b.a₃ S = 0 by linear_combination e6) with a3 | b3
    · rw [a3] at e5 e4 e3
      exact no_N_aux h2 h3 S a b v a4 b4 a3 (by linear_combination e5) (by linear_combination e4)
        (by linear_combination e3)
    · rw [b3] at e5 e4 e3
      exact no_N_aux h2 h3 S b a v b4 a4 b3 (by linear_combination e5) (by linear_combination e4)
        (by linear_combination e3)
  · rw [a4] at e7 e6 e5 e4
    have a3 : a.a₃ S = 0 := (mul_eq_zero.1 (by linear_combination e7)).resolve_right b4
    rw [a3] at e6 e5 e4
    have a2 : a.a₂ S = 0 := (mul_eq_zero.1 (by linear_combination e6)).resolve_right b4
    rw [a2] at e5 e4
    have a1 : a.a₁ = 0 := (mul_eq_zero.1 (by linear_combination e5)).resolve_right b4
    rw [a1] at e4
    refine not_sq h2 h3 S (a.c * b.μ * S.κ + v.μ * S.κ) ?_
    rw [← e4]
    simp only [El.a₀, El.a₄, map_add, map_mul]
    ring

/-- `a b + v` does not have the parts of degree three and more of `N' = N² (N² - 6 L X) + 2 L³`. -/
theorem no_N (S : Shape K) (a b v : El K) (e8 : a.a₄ S * b.a₄ S = 0)
    (e7 : a.a₄ S * b.a₃ S + a.a₃ S * b.a₄ S = 0)
    (e6 : a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = 0)
    (e5 : a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S = 0)
    (e4 : a.a₄ S * b.a₀ + a.a₃ S * b.a₁ + a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + a.a₀ * b.a₄ S + v.a₄ S
      = n ^ 2 * (n ^ 2 - 6 * l * x))
    (e3 : a.a₃ S * b.a₀ + a.a₂ S * b.a₁ + a.a₁ * b.a₂ S + a.a₀ * b.a₃ S + v.a₃ S = 2 * l ^ 3) :
    False := by
  rcases mul_eq_zero.1 e8 with a4 | b4
  · exact no_N_aux' h2 h3 S a b v a4 e7 e6 e5 e4 e3
  · exact no_N_aux' h2 h3 S b a v b4 (by linear_combination e7) (by linear_combination e6)
      (by linear_combination e5) (by linear_combination e4) (by linear_combination e3)

omit h2 in
theorem cubic_factor (S : Shape K) (a b : El K) (h : a.a₃ S * b.a₃ S = 9 * n ^ 4 * x ^ 2) :
    ev 0 1 1 (b.a₃ S) = 0 := by
  by_contra hb
  at_pt p := h, 0, 1, 1
  have ha : ev 0 1 1 (a.a₃ S) = 0 := (mul_eq_zero.1 (by linear_combination p)).resolve_right hb
  rw [El.ev_a₃] at ha
  have ma : a.μ = 0 :=
    (mul_eq_zero.1 ha).resolve_right fun h0 => hb (by rw [El.ev_a₃, h0, mul_zero])
  rw [El.a₃, ma, map_zero] at h
  have h' : -2 * C a.ν * b.a₃ S = 9 * n ^ 2 * x :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 n_ne) x_ne) (by linear_combination h)
  at_pt p := h', 0, 1, 1
  at_pt p' := h', 1, 1, 0
  have : -2 * a.ν = 0 := (mul_eq_zero.1 (by linear_combination p)).resolve_right hb
  rw [this] at p'
  exact mul_ne_zero h3 h3 (by linear_combination -p')

theorem no_L_aux (S : Shape K) (a b : El K) (a4 : a.a₄ S = 0)
    (e7 : a.a₄ S * b.a₃ S + a.a₃ S * b.a₄ S = 0)
    (e6 : a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = 9 * n ^ 4 * x ^ 2)
    (e5 : a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S
      = l * n ^ 4 - 12 * l ^ 2 * n ^ 2 * x) : False := by
  rw [a4] at e7 e6 e5
  by_cases b4 : b.a₄ S = 0
  · rw [b4] at e6 e5
    have e : a.a₃ S * b.a₃ S = 9 * n ^ 4 * x ^ 2 := by linear_combination e6
    have hb := cubic_factor h3 S a b e
    have ha := cubic_factor h3 S b a ((mul_comm _ _).trans e)
    at_pt p := e5, 0, 1, 1
    rw [ha, hb] at p
    exact one_ne_zero (by linear_combination -p)
  · have a3 : a.a₃ S = 0 := (mul_eq_zero.1 (by linear_combination e7)).resolve_right b4
    have ma := El.μ_eq_zero a4 b4
    have na := El.ν_eq_zero h2 a3 ma
    rw [a3] at e6 e5
    simp only [El.a₂, El.a₄, ma, na, map_zero] at e6 e5
    at_pt p := e6, 0, 1, 1
    at_pt p' := e6, 1, 1, 0
    at_pt p5 := e5, 0, 1, 1
    have hc : a.la * b.μ * S.κ ≠ 0 := fun h0 => mul_ne_zero h3 h3 (by
      linear_combination -p' + ev 1 1 0 S.q ^ 3 * h0)
    have hq : ev 0 1 1 S.q = 0 :=
      (pow_eq_zero_iff three_ne_zero).1
        ((mul_eq_zero.1 (by linear_combination p)).resolve_left hc)
    rw [hq] at p5
    exact one_ne_zero (by linear_combination -p5)

/-- `a b` does not have the parts of degree five and more of
`L' = 9 N⁴ X² + (L N⁴ - 12 L² N² X) + 3 L⁴`. -/
theorem no_L (S : Shape K) (a b : El K) (e8 : a.a₄ S * b.a₄ S = 0)
    (e7 : a.a₄ S * b.a₃ S + a.a₃ S * b.a₄ S = 0)
    (e6 : a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = 9 * n ^ 4 * x ^ 2)
    (e5 : a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S
      = l * n ^ 4 - 12 * l ^ 2 * n ^ 2 * x) : False := by
  rcases mul_eq_zero.1 e8 with a4 | b4
  · exact no_L_aux h2 h3 S a b a4 e7 e6 e5
  · exact no_L_aux h2 h3 S b a b4 (by linear_combination e7) (by linear_combination e6)
      (by linear_combination e5)

omit h3 in
/-- Two products do not give `X' = L² - 2 N² X`. -/
theorem no_X (S : Shape K) (v : El K) (hν : v.ν = 0) (e4 : v.a₄ S = 0)
    (e3 : v.a₃ S = -2 * n ^ 2 * x) (e2 : v.a₂ S = l ^ 2) : False := by
  simp only [El.a₂, El.a₃, El.a₄, hν, map_zero, Shape.q] at e4 e3 e2
  have pt : ∀ t, v.μ * (ev 1 1 t S.l₁ * ev 1 1 t S.l₂ * ev 1 1 t S.s) ≠ 0 := fun t h0 => by
    at_pt p := e3, 1, 1, t
    exact h2 (by linear_combination p - h0)
  have hκ : S.κ = 0 := by
    by_contra hκ
    at_pt p := e4, 1, 1, 0
    refine mul_ne_zero hκ (pow_ne_zero 2 (pt 0)) ?_
    linear_combination v.μ * ev 1 1 0 S.s ^ 2 * p
  obtain ⟨α, β, e⟩ := S.h₁.no_l 1 1 fun t ht => pt t (by rw [ht]; ring)
  obtain ⟨α', β', e'⟩ := S.hs.no_l 1 1 fun t ht => pt t (by rw [ht]; ring)
  have hw := S.hsw hκ (fun h0 => pt 0 (by rw [h0]; simp)) (by
    simp only [e', map_add, map_mul, ev_C, ev_x, ev_n]; ring)
  rw [e] at e2
  at_pt p := e2, 0, 0, 1
  rw [hw] at p
  exact one_ne_zero (by linear_combination -p)

omit h2 h3 in
/-- A linear form whose square divides `N⁴ X` is a multiple of `N`. -/
theorem IsLin.sq_dvd {r y : A K} {k : K} (hr : IsLin r) (hk : k ≠ 0)
    (h : r ^ 2 * y = C k * n ^ 4 * x) : ∃ β : K, r = C β * n := by
  obtain ⟨α, β, rfl⟩ := hr.no_l 1 1 fun t ht => by
    at_pt e := h, 1, 1, t
    rw [ht] at e
    exact hk (by linear_combination -e)
  by_cases hα : α = 0
  · exact ⟨β, by simp [hα]⟩
  by_cases hβ : β = 0
  · have h' : C α ^ 2 * x * y = C k * n ^ 4 :=
      mul_left_cancel₀ x_ne (by rw [hβ, map_zero] at h; linear_combination h)
    at_pt e := h', 0, 1, 0
    exact absurd (by linear_combination -e) hk
  · at_pt e := h, β, (-α), 0
    exact absurd (by linear_combination -e) (mul_ne_zero (mul_ne_zero hk (pow_ne_zero 4 hα)) hβ)

omit h3 in
theorem scaled_aux (S : Shape K) {u r h : A K} {u₀ c : K} (hu : IsLin u) (hu0 : u ≠ 0)
    (hr : IsLin r) (e5 : C c * (r * S.q ^ 2) = -2 * u ^ 2 * n ^ 2 * x)
    (e4 : S.q * h = u ^ 2 * l ^ 2 - 4 * C u₀ * u * n ^ 2 * x)
    (hh : ev 0 0 1 S.q = 0 → ev 0 0 1 r = 0 → ev 0 0 1 h = 0) : False := by
  have h2' : (2 : A K) ≠ 0 := fun h0 => h2 (by
    simpa only [map_ofNat, map_zero] using congrArg (ev 0 0 0) h0)
  have hq : n ∣ S.q := by
    by_contra hq
    have hq2 : ¬ n ∣ S.q ^ 2 := fun h => hq (n_prime.dvd_of_dvd_pow h)
    have hd : n ∣ (C c * r) * S.q ^ 2 := ⟨-2 * u ^ 2 * n * x, by linear_combination e5⟩
    obtain ⟨β, hβ⟩ := (hr.C_mul c).of_n_dvd ((n_prime.dvd_or_dvd hd).resolve_right hq2)
    have e : C β * S.q ^ 2 = -2 * u ^ 2 * n * x :=
      mul_left_cancel₀ n_ne (by linear_combination e5 - S.q ^ 2 * hβ)
    have hd' : n ∣ C β * S.q ^ 2 := ⟨-2 * u ^ 2 * x, by linear_combination e⟩
    have := ev_of_n_dvd ((n_prime.dvd_or_dvd hd').resolve_right hq2) 0 0
    rw [ev_C] at this
    rw [this, map_zero, zero_mul] at e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h2') (pow_ne_zero 2 hu0)) n_ne)
      x_ne e.symm
  have hd : n ∣ u ^ 2 * l ^ 2 := by
    obtain ⟨g, hg⟩ := hq
    exact ⟨g * h + 4 * C u₀ * u * n * x, by linear_combination h * hg - e4⟩
  have hl : ¬ n ∣ (l : A K) ^ 2 := fun h => by
    have := ev_of_n_dvd h 0 1
    simp [ev_l] at this
  obtain ⟨β, rfl⟩ := hu.of_n_dvd
    (n_prime.dvd_of_dvd_pow ((n_prime.dvd_or_dvd hd).resolve_right hl))
  have hβ : β ≠ 0 := fun h0 => hu0 (by simp [h0])
  have hk : -2 * β ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.2 h2) (pow_ne_zero 2 hβ)
  have hC : (C (-2 * β ^ 2) : A K) = -2 * C β ^ 2 := by
    simp only [map_mul, map_neg, map_pow, map_ofNat]
  obtain ⟨β₁, e₁⟩ := S.h₁.sq_dvd (y := C c * r * S.l₂ ^ 2) hk (by
    rw [hC, Shape.q] at *; linear_combination e5)
  obtain ⟨β₂, e₂⟩ := S.h₂.sq_dvd (y := C c * r * S.l₁ ^ 2) hk (by
    rw [hC, Shape.q] at *; linear_combination e5)
  obtain ⟨α', β', e'⟩ := hr.no_l 1 1 fun t ht => by
    at_pt p := e5, 1, 1, t
    rw [ht] at p
    exact hk (by linear_combination -p)
  have h0 := hh (ev_of_n_dvd hq 0 1) (by
    simp only [e', map_add, map_mul, ev_C, ev_x, ev_n]; ring)
  rw [Shape.q, e₁, e₂] at e4
  have e : C β₁ * C β₂ * h = C β ^ 2 * l ^ 2 - 4 * C u₀ * C β * n * x :=
    mul_left_cancel₀ (pow_ne_zero 2 n_ne) (by linear_combination e4)
  at_pt p := e, 0, 0, 1
  rw [h0] at p
  exact pow_ne_zero 2 hβ (by linear_combination -p)

omit h3 in
theorem no_scaled_aux (S : Shape K) (a b v : El K) (na : a.ν = 0) (nb : b.ν = 0) {u : A K} {u₀ : K}
    (hu : IsLin u) (hu0 : u ≠ 0) (a3 : a.a₃ S = 0)
    (e6 : a.a₂ S * b.a₄ S = 0)
    (e5 : a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S = -2 * u ^ 2 * n ^ 2 * x)
    (e4 : a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + a.a₀ * b.a₄ S + v.a₄ S
      = u ^ 2 * l ^ 2 - 4 * C u₀ * u * n ^ 2 * x) : False := by
  have h2' : (2 : A K) ≠ 0 := fun h0 => h2 (by
    simpa only [map_ofNat, map_zero] using congrArg (ev 0 0 0) h0)
  have hne : -2 * u ^ 2 * n ^ 2 * x ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.2 h2') (pow_ne_zero 2 hu0)) (pow_ne_zero 2 n_ne)) x_ne
  by_cases b4 : b.a₄ S = 0
  · rw [b4] at e5 e4
    have b3 : b.a₃ S ≠ 0 := fun h0 => hne (by rw [← e5, h0]; ring)
    simp only [El.a₃, na, nb, map_zero, mul_zero, zero_mul, sub_zero] at a3 b3
    have hqs := right_ne_zero_of_mul b3
    have ma : a.μ = 0 := C_eq_zero.1 ((mul_eq_zero.1 a3).resolve_right hqs)
    have hκ : S.κ = 0 := by
      rcases mul_eq_zero.1 b4 with h | h
      · exact absurd h (left_ne_zero_of_mul b3)
      · exact C_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
          (pow_ne_zero 2 (left_ne_zero_of_mul hqs)))
    simp only [El.a₂, El.a₃, El.a₄, na, nb, ma, hκ, map_zero] at e5 e4
    refine scaled_aux h2 S (u₀ := u₀) (c := a.la * b.μ)
      (h := C a.la * (C b.la * S.q + C b.μ * S.w) + a.a₁ * C b.μ * S.s) hu hu0 S.hs
      (by rw [map_mul]; linear_combination e5) (by linear_combination e4) fun hq hs => ?_
    simp [hq, hs, S.hsw hκ (right_ne_zero_of_mul hqs) hs]
  · have a2 : a.a₂ S = 0 := (mul_eq_zero.1 e6).resolve_right b4
    rw [a2] at e5 e4
    simp only [El.a₀, El.a₃, El.a₄, nb, map_zero] at e5 e4
    refine scaled_aux h2 S (u₀ := u₀) (c := b.μ * S.κ)
      (h := a.a₁ * C b.μ * S.s + (C a.c * C b.μ + C v.μ) * C S.κ * S.q) hu hu0 a.h₁
      (by rw [map_mul]; linear_combination e5) (by linear_combination e4) fun hq hs => ?_
    simp [hq, hs]

omit h2 h3 in
/-- Without `X'`, degree seven does not occur unless degree eight does. -/
theorem deg_seven (S : Shape K) (a b : El K) (na : a.ν = 0) (nb : b.ν = 0)
    (e8 : a.a₄ S * b.a₄ S = 0) : a.a₄ S * b.a₃ S + a.a₃ S * b.a₄ S = 0 := by
  have key : ∀ a b : El K, a.ν = 0 → a.a₄ S = 0 → a.a₃ S * b.a₄ S = 0 := fun a b na a4 => by
    by_cases b4 : b.a₄ S = 0
    · rw [b4, mul_zero]
    · simp [El.a₃, na, El.μ_eq_zero a4 b4]
  rcases mul_eq_zero.1 e8 with a4 | b4
  · rw [key a b na a4, a4]; ring
  · rw [mul_comm (a.a₄ S), key b a nb b4, b4]; ring

omit h3 in
/-- Three products do not give `u² X'` for a polynomial `u + u₀` of degree one. -/
theorem no_scaled (S : Shape K) (a b v : El K) (na : a.ν = 0) (nb : b.ν = 0) {u : A K} {u₀ : K}
    (hu : IsLin u) (hu0 : u ≠ 0) (e8 : a.a₄ S * b.a₄ S = 0)
    (e6 : a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = 0)
    (e5 : a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S
      = -2 * u ^ 2 * n ^ 2 * x)
    (e4 : a.a₄ S * b.a₀ + a.a₃ S * b.a₁ + a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + a.a₀ * b.a₄ S + v.a₄ S
      = u ^ 2 * l ^ 2 - 4 * C u₀ * u * n ^ 2 * x) : False := by
  have key : ∀ a b : El K, a.ν = 0 → b.ν = 0 → a.a₄ S = 0 → a.a₃ S = 0 →
      a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = 0 →
      a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S = -2 * u ^ 2 * n ^ 2 * x →
      a.a₄ S * b.a₀ + a.a₃ S * b.a₁ + a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + a.a₀ * b.a₄ S + v.a₄ S
        = u ^ 2 * l ^ 2 - 4 * C u₀ * u * n ^ 2 * x → False := fun a b na nb a4 a3 e6 e5 e4 => by
    rw [a4, a3] at e6 e5 e4
    exact no_scaled_aux h2 S a b v na nb (u₀ := u₀) hu hu0 a3 (by linear_combination e6)
      (by linear_combination e5) (by linear_combination e4)
  have key' : ∀ a b : El K, a.ν = 0 → b.ν = 0 → a.a₄ S = 0 →
      a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = 0 →
      a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S = -2 * u ^ 2 * n ^ 2 * x →
      a.a₄ S * b.a₀ + a.a₃ S * b.a₁ + a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + a.a₀ * b.a₄ S + v.a₄ S
        = u ^ 2 * l ^ 2 - 4 * C u₀ * u * n ^ 2 * x → False := fun a b na nb a4 e6 e5 e4 => by
    by_cases b4 : b.a₄ S = 0
    · have e : a.a₃ S * b.a₃ S = 0 := by rw [a4, b4] at e6; linear_combination e6
      rcases mul_eq_zero.1 e with a3 | b3
      · exact key a b na nb a4 a3 e6 e5 e4
      · exact key b a nb na b4 b3 (by linear_combination e6) (by linear_combination e5)
          (by linear_combination e4)
    · exact key a b na nb a4 (by simp [El.a₃, na, El.μ_eq_zero a4 b4]) e6 e5 e4
  rcases mul_eq_zero.1 e8 with a4 | b4
  · exact key' a b na nb a4 e6 e5 e4
  · exact key' b a nb na b4 (by linear_combination e6) (by linear_combination e5)
      (by linear_combination e4)

end

end NistP.LowerBound
