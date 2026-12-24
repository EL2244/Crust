import NistP.Formulas.Zeros

/-!
# Sums of three and four points by one function

Affine forms of `2R + T`, `A + B + C`, `A + B + C + D` and `2R + A + B` in which no intermediate
sum is made. Each sum is `(X / F^2, Y / F^3)` for polynomials `X`, `Y`, `F` in the coordinates, and
the only exceptional inputs are equal points. The formulas over common denominators in the
catalogue are homogeneous versions of these.

Sources: K. Eisenträger, K. Lauter, P. L. Montgomery, ePrint 2002/112 (the parabola behind 2R + T);
M. Ciet, M. Joye, K. Lauter, P. L. Montgomery, ePrint 2003/257; P. Longa, A. Miri, ePrint 2008/051;
C. Costello, K. Lauter, ePrint 2011/306 (prescribed zeros of one function).
-/
namespace NistP

open Polynomial

section Polynomials
variable {R : Type*} [CommRing R]

/-- Denominator of `2 (x, y) + (u, v)`. -/
def daddE (x y u v : R) : R := (v - y) ^ 2 - (u - x) ^ 2 * (u + 2 * x)
/-- Numerator of the x-coordinate of `2 (x, y) + (u, v)`. -/
def daddX (x y u v : R) : R :=
  u * daddE x y u v ^ 2 + 4 * ((u - x) * y) * ((v - y) * daddE x y u v + (u - x) ^ 3 * y)
/-- Numerator of the y-coordinate of `2 (x, y) + (u, v)`. -/
def daddY (x y u v : R) : R :=
  ((v - y) * daddE x y u v + 2 * ((u - x) ^ 3 * y))
      * (4 * y * ((v - y) * daddE x y u v + (u - x) ^ 3 * y) + daddE x y u v ^ 2)
    - y * daddE x y u v ^ 3

/-- Denominator of a sum of three points: 0 if they are on a line. -/
def add3N (x₁ y₁ x₂ y₂ x₃ y₃ : R) : R := (y₁ - y₂) * (x₁ - x₃) - (y₁ - y₃) * (x₁ - x₂)
/-- The factor that both numerators of a sum of three points share. -/
def add3U (x₁ y₁ x₂ y₂ x₃ y₃ : R) : R :=
  ((x₁ - x₂) * (x₁ - x₃)) ^ 2 * (x₂ - x₃)
    - add3N x₁ y₁ x₂ y₂ x₃ y₃ * ((y₁ - y₂) * (x₁ - x₃) + (y₁ - y₃) * (x₁ - x₂))
/-- Numerator of the x-coordinate of a sum of three points. -/
def add3X (x₁ y₁ x₂ y₂ x₃ y₃ : R) : R :=
  (x₂ - x₃) * add3U x₁ y₁ x₂ y₂ x₃ y₃ + x₁ * add3N x₁ y₁ x₂ y₂ x₃ y₃ ^ 2
/-- Numerator of the y-coordinate of a sum of three points. -/
def add3Y (x₁ y₁ x₂ y₂ x₃ y₃ : R) : R :=
  -(y₁ * add3N x₁ y₁ x₂ y₂ x₃ y₃ ^ 3 + add3U x₁ y₁ x₂ y₂ x₃ y₃
      * ((x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃) ^ 2 + add3N x₁ y₁ x₂ y₂ x₃ y₃ * (y₃ - y₂)))

/-! Four points: `(x₀, y₀)` and three more, given by their differences `(u, v)` from it. -/

/-- Denominator of a sum of four points. -/
def add4F (ub vb uc vc ud vd : R) : R :=
  ub * ((ub - ud) * (vc * ud - vd * uc)) - uc * ((uc - ud) * (vb * ud - vd * ub))
/-- The factor that both numerators of a sum of four points share. -/
def add4G (ub vb uc vc ud vd : R) : R :=
  (vc * ud - vd * uc) * (vb * ud - vd * ub) * (vb * uc - vc * ub)
    - ub * uc * ud * add4F ub vb uc vc ud vd
/-- The determinant that is 0 if the last three points are on a line. -/
def add4P (ub vb uc vc ud vd : R) : R :=
  (vc * ud - vd * uc) - (vb * ud - vd * ub) + (vb * uc - vc * ub)
/-- The coefficient of `x^2` of the function through the four points. -/
def add4Q (ub vb uc vc ud vd : R) : R :=
  vb * ((ub - ud) * (vc * ud - vd * uc)) - vc * ((uc - ud) * (vb * ud - vd * ub))
/-- Numerator of the x-coordinate of a sum of four points. -/
def add4X (x₀ ub vb uc vc ud vd : R) : R :=
  add4P ub vb uc vc ud vd * add4G ub vb uc vc ud vd + x₀ * add4F ub vb uc vc ud vd ^ 2
/-- Numerator of the y-coordinate of a sum of four points. -/
def add4Y (y₀ ub vb uc vc ud vd : R) : R :=
  -(add4G ub vb uc vc ud vd * (add4Q ub vb uc vc ud vd * add4P ub vb uc vc ud vd
      - add4F ub vb uc vc ud vd * ((ub - uc) * (ub - ud) * (uc - ud)))
    + y₀ * add4F ub vb uc vc ud vd ^ 3)

/-! Twice `(x₀, y₀)`, whose tangent has the slope `M / N`, and two points given by differences. -/

/-- Denominator of `2R + A + B`. -/
def dadd2F (M N uc vc ud vd : R) : R := ud * (ud * (M * uc - vc * N)) - uc * (uc * (M * ud - vd * N))
/-- The factor that both numerators of `2R + A + B` share. -/
def dadd2G (M N uc vc ud vd : R) : R :=
  (vc * ud - vd * uc) * (M * ud - vd * N) * (M * uc - vc * N) - uc * ud * N * dadd2F M N uc vc ud vd
/-- The coefficient of `x^2` of the function with a double zero at `R` and zeros at `A`, `B`. -/
def dadd2Q (M N uc vc ud vd : R) : R := vd * (ud * (M * uc - vc * N)) - vc * (uc * (M * ud - vd * N))
/-- Numerator of the x-coordinate of `2R + A + B`. -/
def dadd2X (x₀ M N uc vc ud vd : R) : R :=
  (vc * ud - vd * uc) * dadd2G M N uc vc ud vd + x₀ * dadd2F M N uc vc ud vd ^ 2
/-- Numerator of the y-coordinate of `2R + A + B`. -/
def dadd2Y (y₀ M N uc vc ud vd : R) : R :=
  -(dadd2G M N uc vc ud vd * (dadd2Q M N uc vc ud vd * (vc * ud - vd * uc)
      - dadd2F M N uc vc ud vd * (uc * ud * (uc - ud)))
    + y₀ * dadd2F M N uc vc ud vd ^ 3)

end Polynomials

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-! ### Lines -/

theorem IsAff.opposite {P Q : Pt a b} {x y₁ y₂ : F} (h₁ : IsAff P x y₁) (h₂ : IsAff Q x y₂)
    (hne : P ≠ Q) : P + Q = 0 ∧ y₂ = -y₁ ∧ y₁ ≠ y₂ := by
  have h := ((h₁.x_eq_iff h₂).1 rfl).resolve_left hne
  refine ⟨add_eq_zero_iff_eq_neg.2 h, ?_, fun e => hne (h₁.point_eq (e ▸ h₂))⟩
  have := (h₁.unique (h ▸ h₂.neg)).2
  rw [this, neg_neg]

omit [DecidableEq F] in
theorem IsAff.x_ne_of_graph {P Q : Pt a b} {x₁ y₁ x₂ y₂ : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (hne : P ≠ Q) (hy : x₁ = x₂ → y₁ = y₂) : x₁ ≠ x₂ := by
  intro e
  have := hy e
  subst e this
  exact hne (h₁.point_eq h₂)

/-- The line `y = l x + m` meets the curve in `P` and `Q` (twice if `P = Q`). -/
def LinePair (P Q : Pt a b) (x₁ x₂ l m : F) : Prop :=
  x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - l ^ 2 * (x₁ + x₂) + a - 2 * l * m = 0 ∧
    IsAff (P + Q) (l ^ 2 - x₁ - x₂) (-(l * (l ^ 2 - x₁ - x₂) + m))

theorem LinePair.chord {P Q : Pt a b} {x₁ y₁ x₂ y₂ l m : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (hx : x₁ ≠ x₂) (e₁ : y₁ = l * x₁ + m) (e₂ : y₂ = l * x₂ + m) :
    LinePair P Q x₁ x₂ l m := by
  subst e₁ e₂
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.2 hx)
    linear_combination h₂.eqn - h₁.eqn
  · convert h₁.add h₂ hx (l := l) (by ring) using 1
    ring

theorem LinePair.tangent {P : Pt a b} {x y l m : F} (h : IsAff P x y) (e : y = l * x + m)
    (hl : l * (2 * y) = 3 * x ^ 2 + a) : LinePair P P x x l m := by
  have hy : 2 * y ≠ 0 := fun h0 => h.not_singular ⟨h0, by rw [← hl, h0, mul_zero]⟩
  subst e
  constructor
  · linear_combination -hl
  · convert h.double hy hl using 1 <;> ring

theorem LinePair.third {P Q S : Pt a b} {x₁ y₁ x₂ x₃ y₃ l m : F} (h : LinePair P Q x₁ x₂ l m)
    (h₁ : IsAff P x₁ y₁) (e₁ : y₁ = l * x₁ + m) (h₃ : IsAff S x₃ y₃) (e₃ : y₃ = l * x₃ + m)
    (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : x₃ = l ^ 2 - x₁ - x₂ ∧ P + Q + S = 0 := by
  have h' := (LinePair.chord h₁ h₃ h13 e₁ e₃).1
  have hx : x₃ = l ^ 2 - x₁ - x₂ := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h23)
    linear_combination h.1 - h'
  refine ⟨hx, add_eq_zero_iff_eq_neg.2 (h.2.point_eq ?_)⟩
  rw [← hx, ← e₃]
  exact h₃.neg

/-! ### Twice a point plus another -/

/-- STATUS: if `T ≠ R` and `2R + T ≠ O`, then `2R + T` is `(daddX / E^2, daddY / E^3)` with
`E = daddE ≠ 0`; `T = -R` and `2R = O` are no exceptions. -/
theorem IsAff.double_add {R T : Pt a b} {x y u v : F} (hR : IsAff R x y) (hT : IsAff T u v)
    (hne : T ≠ R) (h0 : R + R + T ≠ 0) :
    ∃ x' y', IsAff (R + R + T) x' y' ∧ x' * daddE x y u v ^ 2 = daddX x y u v ∧
      y' * daddE x y u v ^ 3 = daddY x y u v ∧ daddE x y u v ≠ 0 := by
  by_cases hx : u = x
  · subst hx
    obtain ⟨h1, h2, h3⟩ := hT.opposite hR hne
    have e : R + R + T = R := by rw [add_assoc, add_comm R T, h1, add_zero]
    subst h2
    refine ⟨u, -v, e.symm ▸ hR, ?_, ?_, ?_⟩
    · simp only [daddX, daddE]; ring
    · simp only [daddY, daddE]; ring
    · have : daddE u (-v) u v = (v - -v) ^ 2 := by simp only [daddE]; ring
      rw [this]; exact pow_ne_zero _ (sub_ne_zero.2 h3)
  · have hh : u - x ≠ 0 := sub_ne_zero.2 hx
    obtain ⟨l, hl⟩ : ∃ l, l * (x - u) = y - v :=
      ⟨(y - v) / (x - u), div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hx))⟩
    have hS := hR.add hT (Ne.symm hx) hl
    have hx3 : l ^ 2 - x - u ≠ x := by
      intro e
      rcases (hS.x_eq_iff hR).1 e with h | h
      · exact hT.ne_zero (by simpa using h)
      · apply h0
        rw [add_assoc, h, add_neg_cancel]
    obtain ⟨e, he⟩ : ∃ e, e = l ^ 2 - x - u - x := ⟨_, rfl⟩
    have he0 : e ≠ 0 := he ▸ sub_ne_zero.2 hx3
    have h5 := hS.add hR hx3 (l := -l - 2 * y / e) (by rw [← he]; field_simp; rw [he]; ring)
    obtain rfl : v = y + l * (u - x) := by linear_combination hl
    obtain rfl : u = l ^ 2 - 2 * x - e := by linear_combination he
    have hE : daddE x y (l ^ 2 - 2 * x - e) (y + l * (l ^ 2 - 2 * x - e - x))
        = (l ^ 2 - 2 * x - e - x) ^ 2 * e := by simp only [daddE]; ring
    refine ⟨_, _, by rw [add_assoc, add_comm]; exact h5, ?_, ?_, ?_⟩
    · simp only [daddX, hE]; field_simp; ring
    · simp only [daddY, hE]; field_simp; ring
    · rw [hE]; exact mul_ne_zero (pow_ne_zero _ hh) he0

/-- STATUS: if `2R + T = O` and `T ≠ R`, the denominator is 0 and `(u - x) y ≠ 0`, so that the
numerators are `s^2` and `s^3` with `s = 2 (u - x)^2 y`. -/
theorem IsAff.double_add_zero {R T : Pt a b} {x y u v : F} (hR : IsAff R x y) (hT : IsAff T u v)
    (hne : T ≠ R) (h0 : R + R + T = 0) :
    daddE x y u v = 0 ∧ u - x ≠ 0 ∧ 2 * y ≠ 0 ∧ daddX x y u v = (2 * (u - x) ^ 2 * y) ^ 2 ∧
      daddY x y u v = (2 * (u - x) ^ 2 * y) ^ 3 := by
  have hT' : T = -(R + R) := eq_neg_of_add_eq_zero_right h0
  have hy : 2 * y ≠ 0 := by
    intro h
    exact hT.ne_zero (by rw [hT', hR.add_self_eq_zero_iff.2 h, neg_zero])
  have hx : u ≠ x := by
    intro e
    subst e
    have := (hT.opposite hR hne).1
    rw [add_assoc, add_comm R T, this, add_zero] at h0
    exact hR.ne_zero h0
  obtain ⟨l, hl⟩ : ∃ l, l * (x - u) = y - v :=
    ⟨(y - v) / (x - u), div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hx))⟩
  have hS := hR.add hT (Ne.symm hx) hl
  have e : R + T = -R := by rw [eq_neg_iff_add_eq_zero, ← h0]; abel
  have hx3 := (hS.unique (e ▸ hR.neg)).1
  have hE : daddE x y u v = 0 := by
    simp only [daddE]
    linear_combination (u - x) ^ 2 * hx3 - (l * (x - u) + (y - v)) * hl
  refine ⟨hE, sub_ne_zero.2 hx, hy, ?_, ?_⟩
  · simp only [daddX, hE]; ring
  · simp only [daddY, hE]; ring

/-- STATUS: the denominator of `2R + T` is 0 exactly if `T = R` or `2R + T = O`. -/
theorem IsAff.daddE_eq_zero_iff {R T : Pt a b} {x y u v : F} (hR : IsAff R x y) (hT : IsAff T u v) :
    daddE x y u v = 0 ↔ T = R ∨ R + R + T = 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨_, _, -, -, -, h'⟩ := hR.double_add hT hc.1 hc.2
    exact h' h
  · intro h
    by_cases hne : T = R
    · subst hne
      obtain ⟨rfl, rfl⟩ := hR.unique hT
      simp [daddE]
    · exact (hR.double_add_zero hT hne (h.resolve_left hne)).1

/-! ### Parabolas -/

/-- The fourth point on a parabola through three points (the first two may be one point at which
the parabola touches the curve). -/
theorem parabola_last {P Q S : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ r s t : F} (h₁ : IsAff P x₁ y₁)
    (h₂ : IsAff Q x₂ y₂) (h₃ : IsAff S x₃ y₃) (e₁ : y₁ = r * x₁ ^ 2 + s * x₁ + t)
    (e₂ : y₂ = r * x₂ ^ 2 + s * x₂ + t) (e₃ : y₃ = r * x₃ ^ 2 + s * x₃ + t)
    (h12 : x₁ ≠ x₂ ∨ (x₁ = x₂ ∧ 2 * y₁ * (2 * r * x₁ + s) = 3 * x₁ ^ 2 + a))
    (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (hr : r ≠ 0)
    (c₃ : r ^ 2 * x₄ = 1 - 2 * r * s - r ^ 2 * (x₁ + x₂ + x₃)) :
    IsAff (-(P + Q + S)) x₄ (r * x₄ ^ 2 + s * x₄ + t) ∧
      ∀ x, (r * x ^ 2 + s * x + t) ^ 2 = x ^ 3 + a * x + b → x₁ ≠ x → x₂ ≠ x → x₃ ≠ x → x = x₄ := by
  have q₁ := h₁.eqn
  have q₂ := h₂.eqn
  have q₃ := h₃.eqn
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = r ^ 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃ + (x₁ + x₂ + x₃) * x₄)
    - (s ^ 2 + 2 * r * t) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = a - 2 * s * t
    - r ^ 2 * (x₁ * x₂ * x₃ + (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * x₄) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = b - t ^ 2 + r ^ 2 * (x₁ * x₂ * x₃ * x₄) := ⟨_, rfl⟩
  rw [e₁] at q₁; rw [e₂] at q₂; rw [e₃] at q₃
  have z₁ : c₂ * x₁ ^ 2 + c₁ * x₁ + c₀ = 0 := by
    rw [hc₂, hc₁, hc₀]; linear_combination x₁ ^ 3 * c₃ - q₁
  have z₂ : c₂ * x₂ ^ 2 + c₁ * x₂ + c₀ = 0 := by
    rw [hc₂, hc₁, hc₀]; linear_combination x₂ ^ 3 * c₃ - q₂
  have z₃ : c₂ * x₃ ^ 2 + c₁ * x₃ + c₀ = 0 := by
    rw [hc₂, hc₁, hc₀]; linear_combination x₃ ^ 3 * c₃ - q₃
  have d12 : c₂ * (x₁ + x₂) + c₁ = 0 := by
    rcases h12 with h | ⟨rfl, h⟩
    · apply mul_left_cancel₀ (sub_ne_zero.2 h); linear_combination z₁ - z₂
    · rw [e₁] at h; rw [hc₂, hc₁]; linear_combination 3 * x₁ ^ 2 * c₃ - h
  have d13 : c₂ * (x₁ + x₃) + c₁ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h13); linear_combination z₁ - z₃
  have k₂ : c₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h23); linear_combination d12 - d13
  have k₁ : c₁ = 0 := by linear_combination d12 - (x₁ + x₂) * k₂
  have k₀ : c₀ = 0 := by linear_combination z₁ - x₁ ^ 2 * k₂ - x₁ * k₁
  rw [k₂] at hc₂; rw [k₁] at hc₁; rw [k₀] at hc₀
  constructor
  · have := isAff_last_zero (a := a) (b := b) 1 (C r * X ^ 2 + C s * X + C t) (k := -r ^ 2)
      (neg_ne_zero.2 (pow_ne_zero _ hr)) [(P, x₁, y₁), (Q, x₂, y₂), (S, x₃, y₃)]
      (by simp [h₁, h₂, h₃, ← e₁, ← e₂, ← e₃]) (x := x₄) (y := r * x₄ ^ 2 + s * x₄ + t)
      (by simp) (by simp)
      (by
        have f₃ := congrArg C c₃
        have f₂ := congrArg C hc₂
        have f₁ := congrArg C hc₁
        have f₀ := congrArg C hc₀
        simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_neg, map_ofNat]
          at f₃ f₂ f₁ f₀ ⊢
        simp only [cubic, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        linear_combination -X ^ 3 * f₃ - X ^ 2 * f₂ - X * f₁ - f₀)
    simpa [add_assoc] using this
  · intro x hx n₁ n₂ n₃
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hr) (mul_ne_zero (sub_ne_zero.2 n₁)
      (mul_ne_zero (sub_ne_zero.2 n₂) (sub_ne_zero.2 n₃))))
    linear_combination -hx + x ^ 3 * c₃ + x ^ 2 * hc₂ + x * hc₁ + hc₀

/-- Three different points do not have one x-coordinate. -/
theorem IsAff.not_three {A B C : Pt a b} {x y₁ y₂ y₃ : F} (h₁ : IsAff A x y₁) (h₂ : IsAff B x y₂)
    (h₃ : IsAff C x y₃) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) : False :=
  hBC (add_left_cancel ((h₁.opposite h₂ hAB).1.trans (h₁.opposite h₃ hAC).1.symm))

/-- Different points with `add3N = 0` are on a line. -/
theorem IsAff.add_three_of_add3N {A B C : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h₁ : IsAff A x₁ y₁)
    (h₂ : IsAff B x₂ y₂) (h₃ : IsAff C x₃ y₃) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hn : add3N x₁ y₁ x₂ y₂ x₃ y₃ = 0) : A + B + C = 0 := by
  simp only [add3N] at hn
  have h12 : x₁ ≠ x₂ := by
    rintro rfl
    have : x₁ = x₃ := by
      apply mul_left_cancel₀ (sub_ne_zero.2 (h₁.opposite h₂ hAB).2.2); linear_combination hn
    subst this
    exact h₁.not_three h₂ h₃ hAB hAC hBC
  obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x₂) = y₁ - y₂ :=
    ⟨(y₁ - y₂) / (x₁ - x₂), div_mul_cancel₀ _ (sub_ne_zero.2 h12)⟩
  have e₁ : y₁ = l * x₁ + (y₁ - l * x₁) := by ring
  have e₂ : y₂ = l * x₂ + (y₁ - l * x₁) := by linear_combination hl
  have e₃ : y₃ = l * x₃ + (y₁ - l * x₁) := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h12); linear_combination hn + (x₁ - x₃) * hl
  refine ((LinePair.chord h₁ h₂ h12 e₁ e₂).third h₁ e₁ h₃ e₃ ?_ ?_).2
  · exact h₁.x_ne_of_graph h₃ hAC fun e => by rw [e₃, ← e]; ring
  · exact h₂.x_ne_of_graph h₃ hBC fun e => by rw [e₃, e₂, e]

/-! ### Three points -/

/-- STATUS: if `A`, `B`, `C` are different points and `A + B + C ≠ O`, the sum is
`(add3X / n^2, add3Y / n^3)` with `n = add3N ≠ 0`; opposite points are no exception. -/
theorem IsAff.add_three {A B C : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h₁ : IsAff A x₁ y₁)
    (h₂ : IsAff B x₂ y₂) (h₃ : IsAff C x₃ y₃) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h0 : A + B + C ≠ 0) :
    ∃ x' y', IsAff (A + B + C) x' y' ∧
      x' * add3N x₁ y₁ x₂ y₂ x₃ y₃ ^ 2 = add3X x₁ y₁ x₂ y₂ x₃ y₃ ∧
      y' * add3N x₁ y₁ x₂ y₂ x₃ y₃ ^ 3 = add3Y x₁ y₁ x₂ y₂ x₃ y₃ ∧
      add3N x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0 := by
  have hn : add3N x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0 := fun h => h0 (h₁.add_three_of_add3N h₂ h₃ hAB hAC hBC h)
  by_cases h12 : x₁ = x₂
  · subst h12
    obtain ⟨e, rfl, -⟩ := h₁.opposite h₂ hAB
    refine ⟨x₃, y₃, by rw [e, zero_add]; exact h₃, ?_, ?_, hn⟩ <;>
      simp only [add3X, add3Y, add3U, add3N] <;> ring
  by_cases h13 : x₁ = x₃
  · subst h13
    obtain ⟨e, rfl, -⟩ := h₁.opposite h₃ hAC
    refine ⟨x₂, y₂, by rw [add_right_comm, e, zero_add]; exact h₂, ?_, ?_, hn⟩ <;>
      simp only [add3X, add3Y, add3U, add3N] <;> ring
  by_cases h23 : x₂ = x₃
  · subst h23
    obtain ⟨e, rfl, -⟩ := h₂.opposite h₃ hBC
    refine ⟨x₁, y₁, by rw [add_assoc, e, add_zero]; exact h₁, ?_, ?_, hn⟩ <;>
      simp only [add3X, add3Y, add3U, add3N] <;> ring
  have n12 := sub_ne_zero.2 h12
  have n13 := sub_ne_zero.2 h13
  have n23 := sub_ne_zero.2 h23
  obtain ⟨r, hr⟩ : ∃ r, r * ((x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)) = add3N x₁ y₁ x₂ y₂ x₃ y₃ :=
    ⟨_, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero n12 n13) n23)⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact hn (by rw [← hr, zero_mul])
  obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x₂) = y₁ - y₂ := ⟨_, div_mul_cancel₀ _ n12⟩
  obtain ⟨s, hs⟩ : ∃ s, s = l - r * (x₁ + x₂) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = y₁ - r * x₁ ^ 2 - s * x₁ := ⟨_, rfl⟩
  have e₁ : y₁ = r * x₁ ^ 2 + s * x₁ + t := by rw [ht]; ring
  have e₂ : y₂ = r * x₂ ^ 2 + s * x₂ + t := by rw [ht, hs]; linear_combination hl
  have e₃ : y₃ = r * x₃ ^ 2 + s * x₃ + t := by
    rw [ht, hs]
    simp only [add3N] at hr
    apply mul_left_cancel₀ n12
    linear_combination (x₁ - x₃) * hl - hr
  have h4 := (parabola_last h₁ h₂ h₃ e₁ e₂ e₃ (Or.inl h12) h13 h23 hr0
    (x₄ := (1 - 2 * r * s - r ^ 2 * (x₁ + x₂ + x₃)) / r ^ 2) (by field_simp)).1.neg
  rw [neg_neg] at h4
  clear ht hs hl hr
  subst e₁ e₂ e₃
  refine ⟨_, _, h4, ?_, ?_, hn⟩ <;> simp only [add3X, add3Y, add3U, add3N] <;> field_simp <;> ring

/-- STATUS: if three different points add up to `O`, the denominator is 0, their x-coordinates differ,
and the numerators are `s^2` and `s^3` with `s = -(x₁ - x₂)(x₁ - x₃)(x₂ - x₃)`. -/
theorem IsAff.add_three_zero {A B C : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h₁ : IsAff A x₁ y₁)
    (h₂ : IsAff B x₂ y₂) (h₃ : IsAff C x₃ y₃) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h0 : A + B + C = 0) :
    add3N x₁ y₁ x₂ y₂ x₃ y₃ = 0 ∧ x₁ - x₂ ≠ 0 ∧ x₁ - x₃ ≠ 0 ∧ x₂ - x₃ ≠ 0 ∧
      add3X x₁ y₁ x₂ y₂ x₃ y₃ = (-((x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃))) ^ 2 ∧
      add3Y x₁ y₁ x₂ y₂ x₃ y₃ = (-((x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃))) ^ 3 := by
  have h12 : x₁ ≠ x₂ := by
    rintro rfl
    rw [(h₁.opposite h₂ hAB).1, zero_add] at h0
    exact h₃.ne_zero h0
  have h13 : x₁ ≠ x₃ := by
    rintro rfl
    rw [add_right_comm, (h₁.opposite h₃ hAC).1, zero_add] at h0
    exact h₂.ne_zero h0
  have h23 : x₂ ≠ x₃ := by
    rintro rfl
    rw [add_assoc, (h₂.opposite h₃ hBC).1, add_zero] at h0
    exact h₁.ne_zero h0
  obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x₂) = y₁ - y₂ := ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 h12)⟩
  have hS := h₁.add h₂ h12 hl
  rw [add_eq_zero_iff_eq_neg.1 h0] at hS
  obtain ⟨ex, ey⟩ := hS.unique h₃.neg
  rw [ex] at ey
  have hn : add3N x₁ y₁ x₂ y₂ x₃ y₃ = 0 := by
    simp only [add3N]; linear_combination (x₁ - x₂) * ey - (x₁ - x₃) * hl
  refine ⟨hn, sub_ne_zero.2 h12, sub_ne_zero.2 h13, sub_ne_zero.2 h23, ?_, ?_⟩ <;>
    simp only [add3X, add3Y, add3U, hn] <;> ring

/-- STATUS: the denominator of `A + B + C` is 0 exactly if two of the points are equal or the sum
is `O`. -/
theorem IsAff.add3N_eq_zero_iff {A B C : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ : F} (h₁ : IsAff A x₁ y₁)
    (h₂ : IsAff B x₂ y₂) (h₃ : IsAff C x₃ y₃) :
    add3N x₁ y₁ x₂ y₂ x₃ y₃ = 0 ↔ A = B ∨ A = C ∨ B = C ∨ A + B + C = 0 := by
  by_cases hAB : A = B
  · subst hAB
    obtain ⟨rfl, rfl⟩ := h₁.unique h₂
    simp [add3N]
  by_cases hAC : A = C
  · subst hAC
    obtain ⟨rfl, rfl⟩ := h₁.unique h₃
    simp [add3N]
  by_cases hBC : B = C
  · subst hBC
    obtain ⟨rfl, rfl⟩ := h₂.unique h₃
    simp [add3N]
  simp only [hAB, hAC, hBC, false_or]
  exact ⟨h₁.add_three_of_add3N h₂ h₃ hAB hAC hBC,
    fun h => (h₁.add_three_zero h₂ h₃ hAB hAC hBC h).1⟩

/-! ### Functions `(x + c) y - q(x)` with five zeros -/

/-- The fifth zero of `(x + c) y - (r x^2 + s x + t)` if the function does not split. -/
theorem quintic_last {A B C' D : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ c r s t : F} (h₁ : IsAff A x₁ y₁)
    (h₂ : IsAff B x₂ y₂) (h₃ : IsAff C' x₃ y₃) (h₄ : IsAff D x₄ y₄)
    (e₁ : y₁ * (x₁ + c) = r * x₁ ^ 2 + s * x₁ + t) (e₂ : y₂ * (x₂ + c) = r * x₂ ^ 2 + s * x₂ + t)
    (e₃ : y₃ * (x₃ + c) = r * x₃ ^ 2 + s * x₃ + t) (e₄ : y₄ * (x₄ + c) = r * x₄ ^ 2 + s * x₄ + t)
    (h12 : x₁ ≠ x₂ ∨ (x₁ = x₂ ∧
      (x₁ + c) * (3 * x₁ ^ 2 + a) + 2 * y₁ ^ 2 - 2 * y₁ * (2 * r * x₁ + s) = 0))
    (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hk : r * c ^ 2 - s * c + t ≠ 0) :
    IsAff (-(A + B + C' + D)) (r ^ 2 - 2 * c - (x₁ + x₂ + x₃ + x₄))
      (r ^ 3 - 3 * r * c + 3 * s - (y₁ + y₂ + y₃ + y₄)) := by
  have q₁ := h₁.eqn
  have q₂ := h₂.eqn
  have q₃ := h₃.eqn
  have q₄ := h₄.eqn
  have u : ∀ {x y : F}, y * (x + c) = r * x ^ 2 + s * x + t → x + c ≠ 0 := by
    intro x y e h
    exact hk (by linear_combination (y - r * (x - c) - s) * h - e)
  obtain ⟨x₅, c₄⟩ : ∃ x, x = r ^ 2 - 2 * c - (x₁ + x₂ + x₃ + x₄) := ⟨_, rfl⟩
  rw [← c₄]
  obtain ⟨c₃, hc₃⟩ : ∃ z, z = c ^ 2 + a - 2 * r * s - (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃
    + x₂ * x₄ + x₃ * x₄ + (x₁ + x₂ + x₃ + x₄) * x₅) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ z, z = 2 * a * c + b - s ^ 2 - 2 * r * t + (x₁ * x₂ * x₃ + x₁ * x₂ * x₄
    + x₁ * x₃ * x₄ + x₂ * x₃ * x₄
    + (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄) * x₅) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ z, z = a * c ^ 2 + 2 * b * c - 2 * s * t - (x₁ * x₂ * x₃ * x₄
    + (x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄) * x₅) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ z, z = b * c ^ 2 - t ^ 2 + x₁ * x₂ * x₃ * x₄ * x₅ := ⟨_, rfl⟩
  have z₁ : c₃ * x₁ ^ 3 + c₂ * x₁ ^ 2 + c₁ * x₁ + c₀ = 0 := by
    rw [hc₃, hc₂, hc₁, hc₀]
    linear_combination (y₁ * (x₁ + c) + (r * x₁ ^ 2 + s * x₁ + t)) * e₁ - (x₁ + c) ^ 2 * q₁
      - x₁ ^ 4 * c₄
  have z₂ : c₃ * x₂ ^ 3 + c₂ * x₂ ^ 2 + c₁ * x₂ + c₀ = 0 := by
    rw [hc₃, hc₂, hc₁, hc₀]
    linear_combination (y₂ * (x₂ + c) + (r * x₂ ^ 2 + s * x₂ + t)) * e₂ - (x₂ + c) ^ 2 * q₂
      - x₂ ^ 4 * c₄
  have z₃ : c₃ * x₃ ^ 3 + c₂ * x₃ ^ 2 + c₁ * x₃ + c₀ = 0 := by
    rw [hc₃, hc₂, hc₁, hc₀]
    linear_combination (y₃ * (x₃ + c) + (r * x₃ ^ 2 + s * x₃ + t)) * e₃ - (x₃ + c) ^ 2 * q₃
      - x₃ ^ 4 * c₄
  have z₄ : c₃ * x₄ ^ 3 + c₂ * x₄ ^ 2 + c₁ * x₄ + c₀ = 0 := by
    rw [hc₃, hc₂, hc₁, hc₀]
    linear_combination (y₄ * (x₄ + c) + (r * x₄ ^ 2 + s * x₄ + t)) * e₄ - (x₄ + c) ^ 2 * q₄
      - x₄ ^ 4 * c₄
  have d12 : c₃ * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + c₂ * (x₁ + x₂) + c₁ = 0 := by
    rcases h12 with h | ⟨rfl, h⟩
    · apply mul_left_cancel₀ (sub_ne_zero.2 h); linear_combination z₁ - z₂
    · rw [hc₃, hc₂, hc₁]
      linear_combination (x₁ + c) * h - 2 * (x₁ + c) * q₁ + 2 * (2 * r * x₁ + s) * e₁
        - 4 * x₁ ^ 3 * c₄
  have d13 : c₃ * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2) + c₂ * (x₁ + x₃) + c₁ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h13); linear_combination z₁ - z₃
  have d14 : c₃ * (x₁ ^ 2 + x₁ * x₄ + x₄ ^ 2) + c₂ * (x₁ + x₄) + c₁ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h14); linear_combination z₁ - z₄
  have d123 : c₃ * (x₁ + x₂ + x₃) + c₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h23); linear_combination d12 - d13
  have d124 : c₃ * (x₁ + x₂ + x₄) + c₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h24); linear_combination d12 - d14
  have k₃ : c₃ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h34); linear_combination d123 - d124
  have k₂ : c₂ = 0 := by linear_combination d123 - (x₁ + x₂ + x₃) * k₃
  have k₁ : c₁ = 0 := by
    linear_combination d12 - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) * k₃ - (x₁ + x₂) * k₂
  have k₀ : c₀ = 0 := by linear_combination z₁ - x₁ ^ 3 * k₃ - x₁ ^ 2 * k₂ - x₁ * k₁
  rw [k₃] at hc₃; rw [k₂] at hc₂; rw [k₁] at hc₁; rw [k₀] at hc₀
  -- the value and the derivative of the norm at `-c`
  have hA : (x₁ + c) * (x₂ + c) * (x₃ + c) * (x₄ + c) * (x₅ + c) = (r * c ^ 2 - s * c + t) ^ 2 := by
    linear_combination c ^ 4 * c₄ + c ^ 3 * hc₃ - c ^ 2 * hc₂ + c * hc₁ - hc₀
  have hB : (x₁ + c) * (x₂ + c) * (x₃ + c) * (x₄ + c) + ((x₁ + c) * (x₂ + c) * (x₃ + c)
      + (x₁ + c) * (x₂ + c) * (x₄ + c) + (x₁ + c) * (x₃ + c) * (x₄ + c)
      + (x₂ + c) * (x₃ + c) * (x₄ + c)) * (x₅ + c)
      = -2 * (r * c ^ 2 - s * c + t) * (s - 2 * r * c) := by
    linear_combination 4 * c ^ 3 * c₄ + 3 * c ^ 2 * hc₃ - 2 * c * hc₂ + hc₁
  have u₅ : x₅ + c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hA
    exact pow_ne_zero 2 hk hA.symm
  have := isAff_last_zero (a := a) (b := b) (X + C c) (C r * X ^ 2 + C s * X + C t) (k := 1)
    one_ne_zero [(A, x₁, y₁), (B, x₂, y₂), (C', x₃, y₃), (D, x₄, y₄)]
    (by simp [h₁, h₂, h₃, h₄, e₁, e₂, e₃, e₄, u e₁, u e₂, u e₃, u e₄]) (x := x₅)
    (y := r ^ 3 - 3 * r * c + 3 * s - (y₁ + y₂ + y₃ + y₄))
    (by
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (u e₁) (u e₂)) (u e₃)) (u e₄))
      linear_combination -(x₅ + c) * ((x₂ + c) * (x₃ + c) * (x₄ + c) * e₁
          + (x₁ + c) * (x₃ + c) * (x₄ + c) * e₂ + (x₁ + c) * (x₂ + c) * (x₄ + c) * e₃
          + (x₁ + c) * (x₂ + c) * (x₃ + c) * e₄)
        - 2 * (s - 2 * r * c) * hA - (r * c ^ 2 - s * c + t) * hB
        - r * (x₁ + c) * (x₂ + c) * (x₃ + c) * (x₄ + c) * (x₅ + c) * c₄)
    (by simpa using u₅)
    (by
      have f₄ := congrArg C c₄
      have f₃ := congrArg C hc₃
      have f₂ := congrArg C hc₂
      have f₁ := congrArg C hc₁
      have f₀ := congrArg C hc₀
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat]
        at f₄ f₃ f₂ f₁ f₀ ⊢
      simp only [cubic, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      linear_combination X ^ 4 * f₄ - X ^ 3 * f₃ - X ^ 2 * f₂ - X * f₁ - f₀)
  simpa [add_assoc] using this

/-- A function that splits into a vertical through one point and a line through three. -/
theorem split_one {A P Q S : Pt a b} {c y₀ x₁ y₁ x₂ y₂ x₃ y₃ r m : F} (hA : IsAff A (-c) y₀)
    (p : LinePair P Q x₁ x₂ r m) (h₁ : IsAff P x₁ y₁) (e₁ : y₁ = r * x₁ + m) (e₂ : y₂ = r * x₂ + m)
    (h₃ : IsAff S x₃ y₃) (e₃ : y₃ = r * x₃ + m) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    IsAff (-(A + (P + Q + S))) (r ^ 2 - 2 * c - (-c + x₁ + x₂ + x₃))
      (r ^ 3 + 3 * m - (y₀ + y₁ + y₂ + y₃)) := by
  obtain ⟨hx, h0⟩ := p.third h₁ e₁ h₃ e₃ h13 h23
  rw [h0, add_zero]
  convert hA.neg using 1
  · linear_combination -hx
  · linear_combination -e₁ - e₂ - e₃ - r * hx

/-- A function that splits into a vertical through two points and a line through two. -/
theorem split_two {A B P Q : Pt a b} {c y₀ y₀' x₁ y₁ x₂ y₂ r m : F} (hA : IsAff A (-c) y₀)
    (hB : IsAff B (-c) y₀') (hAB : A ≠ B) (p : LinePair P Q x₁ x₂ r m) (e₁ : y₁ = r * x₁ + m)
    (e₂ : y₂ = r * x₂ + m) :
    IsAff (-(A + B + (P + Q))) (r ^ 2 - 2 * c - (-c + -c + x₁ + x₂))
      (r ^ 3 + 3 * m - (y₀ + y₀' + y₁ + y₂)) := by
  obtain ⟨h0, hy, -⟩ := hA.opposite hB hAB
  rw [h0, zero_add]
  convert p.2.neg using 1
  · ring
  · linear_combination -e₁ - e₂ - hy

/-- STATUS: if four different points are zeros of `(x + c) y - (r x^2 + s x + t)`, minus their sum
is the finite point `(r^2 - 2c - ∑ xᵢ, r^3 - 3 r c + 3 s - ∑ yᵢ)`. -/
theorem five_last {A B C D : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ c r s t : F} (h1 : IsAff A x₁ y₁)
    (h2 : IsAff B x₂ y₂) (h3 : IsAff C x₃ y₃) (h4 : IsAff D x₄ y₄) (hAB : A ≠ B) (hAC : A ≠ C)
    (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (e₁ : y₁ * (x₁ + c) = r * x₁ ^ 2 + s * x₁ + t) (e₂ : y₂ * (x₂ + c) = r * x₂ ^ 2 + s * x₂ + t)
    (e₃ : y₃ * (x₃ + c) = r * x₃ ^ 2 + s * x₃ + t) (e₄ : y₄ * (x₄ + c) = r * x₄ ^ 2 + s * x₄ + t) :
    IsAff (-(A + B + C + D)) (r ^ 2 - 2 * c - (x₁ + x₂ + x₃ + x₄))
      (r ^ 3 - 3 * r * c + 3 * s - (y₁ + y₂ + y₃ + y₄)) := by
  by_cases hk : r * c ^ 2 - s * c + t = 0
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + r * c := ⟨s - r * c, by ring⟩
    have sp : ∀ {x y : F}, y * (x + c) = r * x ^ 2 + (m + r * c) * x + t → x = -c ∨ y = r * x + m := by
      intro x y e
      have : (x - -c) * (y - (r * x + m)) = 0 := by linear_combination e + hk
      simpa only [mul_eq_zero, sub_eq_zero] using this
    have xn : ∀ {P Q : Pt a b} {x y x' y' : F}, IsAff P x y → IsAff Q x' y' → P ≠ Q →
        y = r * x + m → y' = r * x' + m → x ≠ x' :=
      fun h h' hne e e' => h.x_ne_of_graph h' hne fun w => by rw [e, e', w]
    have ch : ∀ {P Q : Pt a b} {x y x' y' : F}, IsAff P x y → IsAff Q x' y' → P ≠ Q →
        y = r * x + m → y' = r * x' + m → LinePair P Q x x' r m :=
      fun h h' hne e e' => LinePair.chord h h' (xn h h' hne e e') e e'
    rcases sp e₁ with v1 | v1 <;> rcases sp e₂ with v2 | v2 <;> rcases sp e₃ with v3 | v3 <;>
      rcases sp e₄ with v4 | v4
    · exact (IsAff.not_three (v1 ▸ h1) (v2 ▸ h2) (v3 ▸ h3) hAB hAC hBC).elim
    · exact (IsAff.not_three (v1 ▸ h1) (v2 ▸ h2) (v3 ▸ h3) hAB hAC hBC).elim
    · exact (IsAff.not_three (v1 ▸ h1) (v2 ▸ h2) (v4 ▸ h4) hAB hAD hBD).elim
    · convert split_two (v1 ▸ h1) (v2 ▸ h2) hAB (ch h3 h4 hCD v3 v4) v3 v4
        using 1 <;> first | abel1 | (linear_combination -v1 - v2) | ring1
    · exact (IsAff.not_three (v1 ▸ h1) (v3 ▸ h3) (v4 ▸ h4) hAC hAD hCD).elim
    · convert split_two (v1 ▸ h1) (v3 ▸ h3) hAC (ch h2 h4 hBD v2 v4) v2 v4
        using 1 <;> first | abel1 | (linear_combination -v1 - v3) | ring1
    · convert split_two (v1 ▸ h1) (v4 ▸ h4) hAD (ch h2 h3 hBC v2 v3) v2 v3
        using 1 <;> first | abel1 | (linear_combination -v1 - v4) | ring1
    · convert split_one (v1 ▸ h1) (ch h2 h3 hBC v2 v3) h2 v2 v3 h4 v4
        (xn h2 h4 hBD v2 v4) (xn h3 h4 hCD v3 v4)
        using 1 <;> first | abel1 | (linear_combination -v1) | ring1
    · exact (IsAff.not_three (v2 ▸ h2) (v3 ▸ h3) (v4 ▸ h4) hBC hBD hCD).elim
    · convert split_two (v2 ▸ h2) (v3 ▸ h3) hBC (ch h1 h4 hAD v1 v4) v1 v4
        using 1 <;> first | abel1 | (linear_combination -v2 - v3) | ring1
    · convert split_two (v2 ▸ h2) (v4 ▸ h4) hBD (ch h1 h3 hAC v1 v3) v1 v3
        using 1 <;> first | abel1 | (linear_combination -v2 - v4) | ring1
    · convert split_one (v2 ▸ h2) (ch h1 h3 hAC v1 v3) h1 v1 v3 h4 v4
        (xn h1 h4 hAD v1 v4) (xn h3 h4 hCD v3 v4)
        using 1 <;> first | abel1 | (linear_combination -v2) | ring1
    · convert split_two (v3 ▸ h3) (v4 ▸ h4) hCD (ch h1 h2 hAB v1 v2) v1 v2
        using 1 <;> first | abel1 | (linear_combination -v3 - v4) | ring1
    · convert split_one (v3 ▸ h3) (ch h1 h2 hAB v1 v2) h1 v1 v2 h4 v4
        (xn h1 h4 hAD v1 v4) (xn h2 h4 hBD v2 v4)
        using 1 <;> first | abel1 | (linear_combination -v3) | ring1
    · convert split_one (v4 ▸ h4) (ch h1 h2 hAB v1 v2) h1 v1 v2 h3 v3
        (xn h1 h3 hAC v1 v3) (xn h2 h3 hBC v2 v3)
        using 1 <;> first | abel1 | (linear_combination -v4) | ring1
    · have p := ch h1 h2 hAB v1 v2
      exact absurd ((p.third h1 v1 h3 v3 (xn h1 h3 hAC v1 v3) (xn h2 h3 hBC v2 v3)).1.trans
        (p.third h1 v1 h4 v4 (xn h1 h4 hAD v1 v4) (xn h2 h4 hBD v2 v4)).1.symm) (xn h3 h4 hCD v3 v4)
  · have xn : ∀ {P Q : Pt a b} {x y x' y' : F}, IsAff P x y → IsAff Q x' y' → P ≠ Q →
        y * (x + c) = r * x ^ 2 + s * x + t → y' * (x' + c) = r * x' ^ 2 + s * x' + t → x ≠ x' := by
      intro P Q x y x' y' h h' hne e e'
      refine h.x_ne_of_graph h' hne ?_
      rintro rfl
      refine mul_right_cancel₀ (fun w => hk ?_) (e.trans e'.symm)
      linear_combination (y - r * (x - c) - s) * w - e
    exact quintic_last h1 h2 h3 h4 e₁ e₂ e₃ e₄ (Or.inl (xn h1 h2 hAB e₁ e₂)) (xn h1 h3 hAC e₁ e₃)
      (xn h1 h4 hAD e₁ e₄) (xn h2 h3 hBC e₂ e₃) (xn h2 h4 hBD e₂ e₄) (xn h3 h4 hCD e₃ e₄) hk

/-- STATUS: if `(x + c) y - (r x^2 + s x + t)` has a double zero at `R` and zeros at `A` and `B`, all
different, then `-(2R + A + B)` is the finite point given by the same sums. -/
theorem five_last_double {R A B : Pt a b} {x₁ y₁ x₃ y₃ x₄ y₄ c r s t : F} (h1 : IsAff R x₁ y₁)
    (h3 : IsAff A x₃ y₃) (h4 : IsAff B x₄ y₄) (hRA : R ≠ A) (hRB : R ≠ B) (hAB : A ≠ B)
    (e₁ : y₁ * (x₁ + c) = r * x₁ ^ 2 + s * x₁ + t)
    (d₁ : (x₁ + c) * (3 * x₁ ^ 2 + a) + 2 * y₁ ^ 2 - 2 * y₁ * (2 * r * x₁ + s) = 0)
    (e₃ : y₃ * (x₃ + c) = r * x₃ ^ 2 + s * x₃ + t) (e₄ : y₄ * (x₄ + c) = r * x₄ ^ 2 + s * x₄ + t) :
    IsAff (-(R + R + A + B)) (r ^ 2 - 2 * c - (x₁ + x₁ + x₃ + x₄))
      (r ^ 3 - 3 * r * c + 3 * s - (y₁ + y₁ + y₃ + y₄)) := by
  by_cases hk : r * c ^ 2 - s * c + t = 0
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + r * c := ⟨s - r * c, by ring⟩
    have sp : ∀ {x y : F}, y * (x + c) = r * x ^ 2 + (m + r * c) * x + t → x = -c ∨ y = r * x + m := by
      intro x y e
      have : (x - -c) * (y - (r * x + m)) = 0 := by linear_combination e + hk
      simpa only [mul_eq_zero, sub_eq_zero] using this
    have xn : ∀ {P Q : Pt a b} {x y x' y' : F}, IsAff P x y → IsAff Q x' y' → P ≠ Q →
        y = r * x + m → y' = r * x' + m → x ≠ x' :=
      fun h h' hne e e' => h.x_ne_of_graph h' hne fun w => by rw [e, e', w]
    have ch : ∀ {P Q : Pt a b} {x y x' y' : F}, IsAff P x y → IsAff Q x' y' → P ≠ Q →
        y = r * x + m → y' = r * x' + m → LinePair P Q x x' r m :=
      fun h h' hne e e' => LinePair.chord h h' (xn h h' hne e e') e e'
    by_cases v1 : x₁ = -c
    · have : 2 * y₁ * (y₁ - (r * x₁ + m)) = 0 := by
        linear_combination d₁ - (3 * x₁ ^ 2 + a - 2 * y₁ * r) * v1
      rcases mul_eq_zero.1 this with hy | l1
      · have nv : ∀ {P : Pt a b} {x y : F}, IsAff P x y → R ≠ P → x ≠ -c := by
          intro P x y h hne e
          obtain ⟨-, w1, w2⟩ := (v1 ▸ h1).opposite (e ▸ h) hne
          exact w2 (by linear_combination hy - w1)
        have v3 := (sp e₃).resolve_left (nv h3 hRA)
        have v4 := (sp e₄).resolve_left (nv h4 hRB)
        rw [h1.add_self_eq_zero_iff.2 hy, zero_add]
        convert (ch h3 h4 hAB v3 v4).2.neg using 1
        · rw [v1]; ring
        · linear_combination -hy - v3 - v4
      · have l1 := sub_eq_zero.1 l1
        rcases sp e₃ with v3 | v3 <;> rcases sp e₄ with v4 | v4
        · exact (IsAff.not_three (v1 ▸ h1) (v3 ▸ h3) (v4 ▸ h4) hRA hRB hAB).elim
        · convert split_two (v1 ▸ h1) (v3 ▸ h3) hRA (ch h1 h4 hRB l1 v4) l1 v4 using 1 <;>
            first | abel1 | (linear_combination -v1 - v3) | ring1
        · convert split_two (v1 ▸ h1) (v4 ▸ h4) hRB (ch h1 h3 hRA l1 v3) l1 v3 using 1 <;>
            first | abel1 | (linear_combination -v1 - v4) | ring1
        · convert split_one (v1 ▸ h1) (ch h1 h3 hRA l1 v3) h1 l1 v3 h4 v4 (xn h1 h4 hRB l1 v4)
            (xn h3 h4 hAB v3 v4) using 1 <;> first | abel1 | (linear_combination -v1) | ring1
    · have l1 := (sp e₁).resolve_left v1
      have p : LinePair R R x₁ x₁ r m := LinePair.tangent h1 l1 (by
        apply mul_left_cancel₀ (sub_ne_zero.2 v1)
        linear_combination 2 * y₁ * l1 - d₁)
      rcases sp e₃ with v3 | v3 <;> rcases sp e₄ with v4 | v4
      · convert split_two (v3 ▸ h3) (v4 ▸ h4) hAB p l1 l1 using 1 <;>
          first | abel1 | (linear_combination -v3 - v4) | ring1
      · convert split_one (v3 ▸ h3) p h1 l1 l1 h4 v4 (xn h1 h4 hRB l1 v4) (xn h1 h4 hRB l1 v4)
          using 1 <;> first | abel1 | (linear_combination -v3) | ring1
      · convert split_one (v4 ▸ h4) p h1 l1 l1 h3 v3 (xn h1 h3 hRA l1 v3) (xn h1 h3 hRA l1 v3)
          using 1 <;> first | abel1 | (linear_combination -v4) | ring1
      · exact absurd ((p.third h1 l1 h3 v3 (xn h1 h3 hRA l1 v3) (xn h1 h3 hRA l1 v3)).1.trans
          (p.third h1 l1 h4 v4 (xn h1 h4 hRB l1 v4) (xn h1 h4 hRB l1 v4)).1.symm)
          (xn h3 h4 hAB v3 v4)
  · have xn : ∀ {P Q : Pt a b} {x y x' y' : F}, IsAff P x y → IsAff Q x' y' → P ≠ Q →
        y * (x + c) = r * x ^ 2 + s * x + t → y' * (x' + c) = r * x' ^ 2 + s * x' + t → x ≠ x' := by
      intro P Q x y x' y' h h' hne e e'
      refine h.x_ne_of_graph h' hne ?_
      rintro rfl
      refine mul_right_cancel₀ (fun w => hk ?_) (e.trans e'.symm)
      linear_combination (y - r * (x - c) - s) * w - e
    exact quintic_last h1 h1 h3 h4 e₁ e₁ e₃ e₄ (Or.inr ⟨rfl, d₁⟩) (xn h1 h3 hRA e₁ e₃)
      (xn h1 h4 hRB e₁ e₄) (xn h1 h3 hRA e₁ e₃) (xn h1 h4 hRB e₁ e₄) (xn h3 h4 hAB e₃ e₄) hk

/-- Four zeros of `y - (r x^2 + s x + t)`, the first two possibly a double one, add up to `O`. -/
theorem parabola_four {A B C D : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ r s t : F} (h1 : IsAff A x₁ y₁)
    (h2 : IsAff B x₂ y₂) (h3 : IsAff C x₃ y₃) (h4 : IsAff D x₄ y₄)
    (h12 : A ≠ B ∨ (A = B ∧ 2 * y₁ * (2 * r * x₁ + s) = 3 * x₁ ^ 2 + a)) (hAC : A ≠ C)
    (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (e₁ : y₁ = r * x₁ ^ 2 + s * x₁ + t) (e₂ : y₂ = r * x₂ ^ 2 + s * x₂ + t)
    (e₃ : y₃ = r * x₃ ^ 2 + s * x₃ + t) (e₄ : y₄ = r * x₄ ^ 2 + s * x₄ + t) : A + B + C + D = 0 := by
  have xn : ∀ {P Q : Pt a b} {x y x' y' : F}, IsAff P x y → IsAff Q x' y' → P ≠ Q →
      y = r * x ^ 2 + s * x + t → y' = r * x' ^ 2 + s * x' + t → x ≠ x' :=
    fun h h' hne e e' => h.x_ne_of_graph h' hne fun w => by rw [e, e', w]
  have n13 := xn h1 h3 hAC e₁ e₃
  have n14 := xn h1 h4 hAD e₁ e₄
  have n23 := xn h2 h3 hBC e₂ e₃
  have n24 := xn h2 h4 hBD e₂ e₄
  have n34 := xn h3 h4 hCD e₃ e₄
  by_cases hr : r = 0
  · subst hr
    have l₁ : y₁ = s * x₁ + t := by rw [e₁]; ring
    have p : LinePair A B x₁ x₂ s t := by
      rcases h12 with h | ⟨rfl, h⟩
      · exact LinePair.chord h1 h2 (xn h1 h2 h e₁ e₂) l₁ (by rw [e₂]; ring)
      · obtain ⟨rfl, rfl⟩ := h1.unique h2
        exact LinePair.tangent h1 l₁ (by linear_combination h)
    exact absurd ((p.third h1 l₁ h3 (by rw [e₃]; ring) n13 n23).1.trans
      (p.third h1 l₁ h4 (by rw [e₄]; ring) n14 n24).1.symm) n34
  · obtain ⟨p, q⟩ := parabola_last h1 h2 h3 e₁ e₂ e₃
      (h12.imp (fun h => xn h1 h2 h e₁ e₂) fun h => ⟨((h.1 ▸ h1).unique h2).1, h.2⟩) n13 n23 hr
      (x₄ := (1 - 2 * r * s - r ^ 2 * (x₁ + x₂ + x₃)) / r ^ 2) (by field_simp)
    rw [← q x₄ (e₄ ▸ h4.eqn) n14 n24 n34, ← e₄] at p
    rw [h4.point_eq p, add_neg_cancel]

omit [DecidableEq F] in
theorem quadratic_three_roots {r s t x₁ x₂ x₃ : F} (hr : r ≠ 0) (e₁ : 0 = r * x₁ ^ 2 + s * x₁ + t)
    (e₂ : 0 = r * x₂ ^ 2 + s * x₂ + t) (e₃ : 0 = r * x₃ ^ 2 + s * x₃ + t) (h12 : x₁ ≠ x₂)
    (h13 : x₁ ≠ x₃) : x₂ = x₃ := by
  apply mul_left_cancel₀ (mul_ne_zero hr (mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13)))
  linear_combination (x₁ - x₃) * (e₂ - e₁) - (x₁ - x₂) * (e₃ - e₁)

/-- STATUS: four different zeros of a function `n y - (r x^2 + s x + t)` with `n`, `r` not both 0
add up to `O`. -/
theorem four_zeros {A B C D : Pt a b} {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ n r s t : F} (h1 : IsAff A x₁ y₁)
    (h2 : IsAff B x₂ y₂) (h3 : IsAff C x₃ y₃) (h4 : IsAff D x₄ y₄) (hAB : A ≠ B) (hAC : A ≠ C)
    (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (hn : n = 0 → r ≠ 0)
    (e₁ : n * y₁ = r * x₁ ^ 2 + s * x₁ + t) (e₂ : n * y₂ = r * x₂ ^ 2 + s * x₂ + t)
    (e₃ : n * y₃ = r * x₃ ^ 2 + s * x₃ + t) (e₄ : n * y₄ = r * x₄ ^ 2 + s * x₄ + t) :
    A + B + C + D = 0 := by
  by_cases h : n = 0
  · have hr := hn h
    rw [h, zero_mul] at e₁ e₂ e₃ e₄
    by_cases h12 : x₁ = x₂
    · subst h12
      have := quadratic_three_roots hr e₁ e₃ e₄
        (by rintro rfl; exact h1.not_three h2 h3 hAB hAC hBC)
        (by rintro rfl; exact h1.not_three h2 h4 hAB hAD hBD)
      subst this
      rw [(h1.opposite h2 hAB).1, zero_add, (h3.opposite h4 hCD).1]
    by_cases h13 : x₁ = x₃
    · subst h13
      have := quadratic_three_roots hr e₁ e₂ e₄ h12
        (by rintro rfl; exact h1.not_three h3 h4 hAC hAD hCD)
      subst this
      rw [add_right_comm A B C, (h1.opposite h3 hAC).1, zero_add, (h2.opposite h4 hBD).1]
    have := quadratic_three_roots hr e₁ e₂ e₃ h12 h13
    subst this
    have := quadratic_three_roots hr e₂ e₁ e₄ (Ne.symm h12)
      (by rintro rfl; exact h2.not_three h3 h4 hBC hBD hCD)
    subst this
    rw [add_assoc A B C, (h2.opposite h3 hBC).1, add_zero, (h1.opposite h4 hAD).1]
  · have dv : ∀ {x y : F}, n * y = r * x ^ 2 + s * x + t →
        y = r / n * x ^ 2 + s / n * x + t / n := by
      intro x y e; field_simp; linear_combination e
    exact parabola_four h1 h2 h3 h4 (Or.inl hAB) hAC hAD hBC hBD hCD (dv e₁) (dv e₂) (dv e₃) (dv e₄)

/-- The same with a double zero. -/
theorem four_zeros_double {R A B : Pt a b} {x₁ y₁ x₃ y₃ x₄ y₄ n r s t : F} (h1 : IsAff R x₁ y₁)
    (h3 : IsAff A x₃ y₃) (h4 : IsAff B x₄ y₄) (hRA : R ≠ A) (hRB : R ≠ B) (hAB : A ≠ B)
    (hn : n = 0 → r ≠ 0) (e₁ : n * y₁ = r * x₁ ^ 2 + s * x₁ + t)
    (d₁ : n * (3 * x₁ ^ 2 + a) = 2 * y₁ * (2 * r * x₁ + s))
    (e₃ : n * y₃ = r * x₃ ^ 2 + s * x₃ + t) (e₄ : n * y₄ = r * x₄ ^ 2 + s * x₄ + t) :
    R + R + A + B = 0 := by
  by_cases h : n = 0
  · have hr := hn h
    rw [h, zero_mul] at e₁ e₃ e₄ d₁
    rcases mul_eq_zero.1 d₁.symm with hy | hd
    · have nv : ∀ {P : Pt a b} {x y : F}, IsAff P x y → R ≠ P → x₁ ≠ x := by
        intro P x y h hne e
        obtain ⟨-, w1, w2⟩ := h1.opposite (e ▸ h) hne
        exact w2 (by linear_combination hy - w1)
      have := quadratic_three_roots hr e₁ e₃ e₄ (nv h3 hRA) (nv h4 hRB)
      subst this
      rw [h1.add_self_eq_zero_iff.2 hy, zero_add, (h3.opposite h4 hAB).1]
    · have dr : ∀ {x : F}, 0 = r * x ^ 2 + s * x + t → x = x₁ := by
        intro x e
        have : r * (x - x₁) ^ 2 = 0 := by linear_combination e₁ - e - (x - x₁) * hd
        simpa [hr, sub_eq_zero] using this
      exact (h1.not_three (dr e₃ ▸ h3) (dr e₄ ▸ h4) hRA hRB hAB).elim
  · have dv : ∀ {x y : F}, n * y = r * x ^ 2 + s * x + t →
        y = r / n * x ^ 2 + s / n * x + t / n := by
      intro x y e; field_simp; linear_combination e
    exact parabola_four h1 h1 h3 h4 (Or.inr ⟨rfl, by field_simp; linear_combination -d₁⟩) hRA hRB
      hRA hRB hAB (dv e₁) (dv e₁) (dv e₃) (dv e₄)

/-! ### Four points -/

theorem add_four_of_ne {A B C D : Pt a b} {x₀ y₀ ub vb uc vc ud vd : F} (hA : IsAff A x₀ y₀)
    (hB : IsAff B (x₀ + ub) (y₀ + vb)) (hC : IsAff C (x₀ + uc) (y₀ + vc))
    (hD : IsAff D (x₀ + ud) (y₀ + vd)) (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C)
    (hBD : B ≠ D) (hCD : C ≠ D) :
    add4P ub vb uc vc ud vd * add4G ub vb uc vc ud vd = add4Q ub vb uc vc ud vd ^ 2
        - add4F ub vb uc vc ud vd * (2 * (ub * uc * ud) * add4P ub vb uc vc ud vd
          + add4F ub vb uc vc ud vd * (3 * x₀ + ub + uc + ud)) ∧
      (add4F ub vb uc vc ud vd ≠ 0 → ∃ x' y', IsAff (A + B + C + D) x' y' ∧
        x' * add4F ub vb uc vc ud vd ^ 2 = add4X x₀ ub vb uc vc ud vd ∧
        y' * add4F ub vb uc vc ud vd ^ 3 = add4Y y₀ ub vb uc vc ud vd) := by
  have cx := congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (congrArg ((vc * ud - vd * uc) * ·) (congrArg₂ (· - ·) hB.eqn hA.eqn))
    (congrArg ((vb * ud - vd * ub) * ·) (congrArg₂ (· - ·) hC.eqn hA.eqn)))
    (congrArg ((vb * uc - vc * ub) * ·) (congrArg₂ (· - ·) hD.eqn hA.eqn))
  have cy := congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (congrArg ((uc * ud * (uc - ud)) * ·) (congrArg₂ (· - ·) hB.eqn hA.eqn))
    (congrArg ((ub * ud * (ub - ud)) * ·) (congrArg₂ (· - ·) hC.eqn hA.eqn)))
    (congrArg ((ub * uc * (ub - uc)) * ·) (congrArg₂ (· - ·) hD.eqn hA.eqn))
  obtain ⟨k, hk⟩ : ∃ k, k = ub * vc * vd * ub * (ud - uc) + uc * vb * vd * uc * (ub - ud)
    + ud * vb * vc * ud * (uc - ub) := ⟨_, rfl⟩
  have hX : add4P ub vb uc vc ud vd * add4G ub vb uc vc ud vd = add4Q ub vb uc vc ud vd ^ 2
      - add4F ub vb uc vc ud vd * (2 * (ub * uc * ud) * add4P ub vb uc vc ud vd
        + add4F ub vb uc vc ud vd * (3 * x₀ + ub + uc + ud)) := by
    linear_combination (norm := (simp only [add4G, add4F, add4P, add4Q]; ring1))
      -add4F ub vb uc vc ud vd * cx
  have hY : -(add4G ub vb uc vc ud vd * (add4Q ub vb uc vc ud vd * add4P ub vb uc vc ud vd
        - add4F ub vb uc vc ud vd * ((ub - uc) * (ub - ud) * (uc - ud))))
      = -add4Q ub vb uc vc ud vd ^ 3 + add4F ub vb uc vc ud vd * (3 * add4Q ub vb uc vc ud vd
        * (ub * uc * ud) * add4P ub vb uc vc ud vd + add4F ub vb uc vc ud vd
          * (3 * x₀ * add4Q ub vb uc vc ud vd - 3 * k
            + add4F ub vb uc vc ud vd * (2 * y₀ + vb + vc + vd))) := by
    rw [hk]
    linear_combination (norm := (simp only [add4G, add4F, add4P, add4Q]; ring1))
      add4Q ub vb uc vc ud vd * add4F ub vb uc vc ud vd * cx + add4F ub vb uc vc ud vd ^ 2 * cy
  refine ⟨hX, fun hF => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c * add4F ub vb uc vc ud vd = ub * uc * ud * add4P ub vb uc vc ud vd :=
    ⟨_, div_mul_cancel₀ _ hF⟩
  obtain ⟨r, hr⟩ : ∃ r, r * add4F ub vb uc vc ud vd = add4Q ub vb uc vc ud vd := ⟨_, div_mul_cancel₀ _ hF⟩
  obtain ⟨s, hs⟩ : ∃ s, s * add4F ub vb uc vc ud vd = k := ⟨_, div_mul_cancel₀ _ hF⟩
  have z : ∀ u v, add4F ub vb uc vc ud vd * u * v + ub * uc * ud * add4P ub vb uc vc ud vd * v
      = add4Q ub vb uc vc ud vd * u ^ 2 + k * u → (y₀ + v) * (x₀ + u + (c - x₀))
        = r * (x₀ + u) ^ 2 + (s + y₀ - 2 * r * x₀) * (x₀ + u) + (r * x₀ ^ 2 - (s + y₀) * x₀ + y₀ * c) := by
    intro u v h
    apply mul_left_cancel₀ hF
    linear_combination h + v * hc - u ^ 2 * hr - u * hs
  have h5 := (five_last hA hB hC hD hAB hAC hAD hBC hBD hCD (c := c - x₀) (r := r)
    (s := s + y₀ - 2 * r * x₀) (t := r * x₀ ^ 2 - (s + y₀) * x₀ + y₀ * c) (by ring)
    (z _ _ (by simp only [hk, add4F, add4P, add4Q]; ring))
    (z _ _ (by simp only [hk, add4F, add4P, add4Q]; ring))
    (z _ _ (by simp only [hk, add4F, add4P, add4Q]; ring))).neg
  rw [neg_neg] at h5
  refine ⟨_, _, h5, ?_, ?_⟩
  · rw [add4X]
    linear_combination (r * add4F ub vb uc vc ud vd + add4Q ub vb uc vc ud vd) * hr
      - 2 * add4F ub vb uc vc ud vd * hc - hX
  · rw [add4Y]
    linear_combination -((r * add4F ub vb uc vc ud vd) ^ 2 + r * add4F ub vb uc vc ud vd
        * add4Q ub vb uc vc ud vd + add4Q ub vb uc vc ud vd ^ 2
        - 3 * (c + x₀) * add4F ub vb uc vc ud vd ^ 2) * hr
      + 3 * add4F ub vb uc vc ud vd * add4Q ub vb uc vc ud vd * hc
      - 3 * add4F ub vb uc vc ud vd ^ 2 * hs - hY

/-- STATUS: if `A`, `B`, `C`, `D` are different points and their sum is not `O`, it is
`(add4X / F^2, add4Y / F^3)` with `F = add4F ≠ 0`. -/
theorem IsAff.add_four {A B C D : Pt a b} {x₀ y₀ xb yb xc yc xd yd : F} (hA : IsAff A x₀ y₀)
    (hB : IsAff B xb yb) (hC : IsAff C xc yc) (hD : IsAff D xd yd) (hAB : A ≠ B) (hAC : A ≠ C)
    (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (h0 : A + B + C + D ≠ 0) :
    ∃ x' y', IsAff (A + B + C + D) x' y' ∧
      x' * add4F (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 2
        = add4X x₀ (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ∧
      y' * add4F (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 3
        = add4Y y₀ (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ∧
      add4F (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ≠ 0 := by
  obtain ⟨ub, rfl⟩ : ∃ u, xb = x₀ + u := ⟨xb - x₀, by ring⟩
  obtain ⟨vb, rfl⟩ : ∃ v, yb = y₀ + v := ⟨yb - y₀, by ring⟩
  obtain ⟨uc, rfl⟩ : ∃ u, xc = x₀ + u := ⟨xc - x₀, by ring⟩
  obtain ⟨vc, rfl⟩ : ∃ v, yc = y₀ + v := ⟨yc - y₀, by ring⟩
  obtain ⟨ud, rfl⟩ : ∃ u, xd = x₀ + u := ⟨xd - x₀, by ring⟩
  obtain ⟨vd, rfl⟩ : ∃ v, yd = y₀ + v := ⟨yd - y₀, by ring⟩
  simp only [add_sub_cancel_left]
  have hF : add4F ub vb uc vc ud vd ≠ 0 := by
    intro hF
    apply h0
    refine four_zeros hA hB hC hD hAB hAC hAD hBC hBD hCD (n := ub * uc * (uc - ub))
      (r := -(vb * uc - vc * ub)) (s := vb * uc ^ 2 - vc * ub ^ 2 + 2 * (vb * uc - vc * ub) * x₀)
      (t := -(vb * uc - vc * ub) * x₀ ^ 2 - (vb * uc ^ 2 - vc * ub ^ 2) * x₀
        + ub * uc * (uc - ub) * y₀) ?_ (by ring) (by ring) (by ring)
      (by simp only [add4F] at hF; linear_combination hF)
    intro hn hr
    obtain ⟨-, n1, n2, n3, -⟩ := hA.add_three_zero hB hC hAB hAC hBC
      (hA.add_three_of_add3N hB hC hAB hAC hBC (by simp only [add3N]; linear_combination -hr))
    exact mul_ne_zero (mul_ne_zero n1 n2) n3 (by linear_combination -hn)
  obtain ⟨x', y', h, hx, hy⟩ := (add_four_of_ne hA hB hC hD hAB hAC hAD hBC hBD hCD).2 hF
  exact ⟨x', y', h, hx, hy, hF⟩

/-- STATUS: if four different points add up to `O`, the denominator is 0 and the numerators satisfy
`X ≠ 0`, `Y^2 = X^3`. -/
theorem IsAff.add_four_zero {A B C D : Pt a b} {x₀ y₀ xb yb xc yc xd yd : F} (hA : IsAff A x₀ y₀)
    (hB : IsAff B xb yb) (hC : IsAff C xc yc) (hD : IsAff D xd yd) (hAB : A ≠ B) (hAC : A ≠ C)
    (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (h0 : A + B + C + D = 0) :
    add4F (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) = 0 ∧
      add4X x₀ (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ≠ 0 ∧
      add4Y y₀ (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 2
        = add4X x₀ (xb - x₀) (yb - y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 3 := by
  obtain ⟨ub, rfl⟩ : ∃ u, xb = x₀ + u := ⟨xb - x₀, by ring⟩
  obtain ⟨vb, rfl⟩ : ∃ v, yb = y₀ + v := ⟨yb - y₀, by ring⟩
  obtain ⟨uc, rfl⟩ : ∃ u, xc = x₀ + u := ⟨xc - x₀, by ring⟩
  obtain ⟨vc, rfl⟩ : ∃ v, yc = y₀ + v := ⟨yc - y₀, by ring⟩
  obtain ⟨ud, rfl⟩ : ∃ u, xd = x₀ + u := ⟨xd - x₀, by ring⟩
  obtain ⟨vd, rfl⟩ : ∃ v, yd = y₀ + v := ⟨yd - y₀, by ring⟩
  simp only [add_sub_cancel_left]
  obtain ⟨hX, h⟩ := add_four_of_ne hA hB hC hD hAB hAC hAD hBC hBD hCD
  have hF : add4F ub vb uc vc ud vd = 0 := by
    by_contra hF
    obtain ⟨_, _, h, -⟩ := h hF
    exact h.ne_zero h0
  have hP : add4P ub vb uc vc ud vd ≠ 0 := fun h => hA.ne_zero (by
    have := hB.add_three_of_add3N hC hD hBC hBD hCD
      (by simp only [add3N, add4P] at h ⊢; linear_combination h)
    rw [← h0, add_assoc, add_assoc, ← add_assoc B, this, add_zero])
  have e₁ : vc * ud - vd * uc ≠ 0 := fun h => hB.ne_zero (by
    have := hA.add_three_of_add3N hC hD hAC hAD hCD (by simp only [add3N]; linear_combination h)
    rwa [show A + B + C + D = B + (A + C + D) by abel, this, add_zero] at h0)
  have e₂ : vb * ud - vd * ub ≠ 0 := fun h => hC.ne_zero (by
    have := hA.add_three_of_add3N hB hD hAB hAD hBD (by simp only [add3N]; linear_combination h)
    rwa [show A + B + C + D = C + (A + B + D) by abel, this, add_zero] at h0)
  have e₃ : vb * uc - vc * ub ≠ 0 := fun h => hD.ne_zero (by
    have := hA.add_three_of_add3N hB hC hAB hAC hBC (by simp only [add3N]; linear_combination h)
    rw [← h0, this, zero_add])
  rw [hF] at hX
  refine ⟨hF, ?_, ?_⟩
  · simp only [add4X, add4G, hF]
    simpa using ⟨hP, ⟨e₁, e₂⟩, e₃⟩
  · simp only [add4X, add4Y, hF]
    linear_combination -(add4P ub vb uc vc ud vd * add4G ub vb uc vc ud vd) ^ 2 * hX

/-! ### Twice a point plus two others -/

/-- A point on the tangent at `R`, other than `R`, is `-2R`. -/
theorem IsAff.on_tangent {R B : Pt a b} {x y u v : F} (hR : IsAff R x y)
    (hB : IsAff B (x + u) (y + v)) (hne : R ≠ B) (h : (3 * x ^ 2 + a) * u - v * (2 * y) = 0) :
    R + R + B = 0 := by
  by_cases hy : 2 * y = 0
  · have hu : u = 0 := by
      rw [hy, mul_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left fun w => hR.not_singular ⟨hy, w⟩
    rw [hu, add_zero] at hB
    obtain ⟨-, w1, w2⟩ := hR.opposite hB hne
    exact absurd (by linear_combination hy - w1) w2
  · obtain ⟨l, hl⟩ : ∃ l, l * (2 * y) = 3 * x ^ 2 + a := ⟨_, div_mul_cancel₀ _ hy⟩
    have e₁ : y = l * x + (y - l * x) := by ring
    have e₂ : y + v = l * (x + u) + (y - l * x) := by
      apply mul_left_cancel₀ hy; linear_combination -h - u * hl
    have n := hR.x_ne_of_graph hB hne fun e => by rw [e₂, ← e]; ring
    exact ((LinePair.tangent hR e₁ hl).third hR e₁ hB e₂ n n).2

theorem double_add_two_of_ne {R A B : Pt a b} {x₀ y₀ uc vc ud vd : F} (hR : IsAff R x₀ y₀)
    (hA : IsAff A (x₀ + uc) (y₀ + vc)) (hB : IsAff B (x₀ + ud) (y₀ + vd)) (hRA : R ≠ A)
    (hRB : R ≠ B) (hAB : A ≠ B) {M N : F} (hM : M = 3 * x₀ ^ 2 + a) (hN : N = 2 * y₀) :
    (vc * ud - vd * uc) * dadd2G M N uc vc ud vd = dadd2Q M N uc vc ud vd ^ 2
        - dadd2F M N uc vc ud vd * (2 * (uc * ud * N) * (vc * ud - vd * uc)
          + dadd2F M N uc vc ud vd * (3 * x₀ + uc + ud)) ∧
      (dadd2F M N uc vc ud vd ≠ 0 → ∃ x' y', IsAff (R + R + A + B) x' y' ∧
        x' * dadd2F M N uc vc ud vd ^ 2 = dadd2X x₀ M N uc vc ud vd ∧
        y' * dadd2F M N uc vc ud vd ^ 3 = dadd2Y y₀ M N uc vc ud vd) := by
  have qc : vc ^ 2 + N * vc = uc ^ 3 + 3 * x₀ * uc ^ 2 + M * uc := by
    rw [hM, hN]; linear_combination hA.eqn - hR.eqn
  have qd : vd ^ 2 + N * vd = ud ^ 3 + 3 * x₀ * ud ^ 2 + M * ud := by
    rw [hM, hN]; linear_combination hB.eqn - hR.eqn
  have hX : (vc * ud - vd * uc) * dadd2G M N uc vc ud vd = dadd2Q M N uc vc ud vd ^ 2
      - dadd2F M N uc vc ud vd * (2 * (uc * ud * N) * (vc * ud - vd * uc)
        + dadd2F M N uc vc ud vd * (3 * x₀ + uc + ud)) := by
    linear_combination (norm := (simp only [dadd2G, dadd2F, dadd2Q]; ring1))
      -dadd2F M N uc vc ud vd * ((M * uc - vc * N) * qd - (M * ud - vd * N) * qc)
  have hY : -(dadd2G M N uc vc ud vd * (dadd2Q M N uc vc ud vd * (vc * ud - vd * uc)
        - dadd2F M N uc vc ud vd * (uc * ud * (uc - ud))))
      = -dadd2Q M N uc vc ud vd ^ 3 + dadd2F M N uc vc ud vd * (3 * dadd2Q M N uc vc ud vd
        * (uc * ud * N) * (vc * ud - vd * uc) + dadd2F M N uc vc ud vd
          * (3 * x₀ * dadd2Q M N uc vc ud vd - 3 * (M * uc * ud * (vc * ud - vd * uc))
            + dadd2F M N uc vc ud vd * (N + vc + vd))) := by
    linear_combination (norm := (simp only [dadd2G, dadd2F, dadd2Q]; ring1))
      dadd2Q M N uc vc ud vd * dadd2F M N uc vc ud vd
          * ((M * uc - vc * N) * qd - (M * ud - vd * N) * qc)
        + N * dadd2F M N uc vc ud vd ^ 2 * (ud ^ 2 * qc - uc ^ 2 * qd)
  refine ⟨hX, fun hF => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c * dadd2F M N uc vc ud vd = uc * ud * N * (vc * ud - vd * uc) :=
    ⟨_, div_mul_cancel₀ _ hF⟩
  obtain ⟨r, hr⟩ : ∃ r, r * dadd2F M N uc vc ud vd = dadd2Q M N uc vc ud vd :=
    ⟨_, div_mul_cancel₀ _ hF⟩
  obtain ⟨s, hs⟩ : ∃ s, s * dadd2F M N uc vc ud vd = M * uc * ud * (vc * ud - vd * uc) :=
    ⟨_, div_mul_cancel₀ _ hF⟩
  have z : ∀ u v, dadd2F M N uc vc ud vd * u * v + uc * ud * N * (vc * ud - vd * uc) * v
      = dadd2Q M N uc vc ud vd * u ^ 2 + M * uc * ud * (vc * ud - vd * uc) * u →
      (y₀ + v) * (x₀ + u + (c - x₀))
        = r * (x₀ + u) ^ 2 + (s + y₀ - 2 * r * x₀) * (x₀ + u) + (r * x₀ ^ 2 - (s + y₀) * x₀ + y₀ * c) := by
    intro u v h
    apply mul_left_cancel₀ hF
    linear_combination h + v * hc - u ^ 2 * hr - u * hs
  have h5 := (five_last_double hR hA hB hRA hRB hAB (c := c - x₀) (r := r)
    (s := s + y₀ - 2 * r * x₀) (t := r * x₀ ^ 2 - (s + y₀) * x₀ + y₀ * c) (by ring)
    (by
      apply mul_left_cancel₀ hF
      linear_combination M * hc - N * hs - c * dadd2F M N uc vc ud vd * hM
        + s * dadd2F M N uc vc ud vd * hN)
    (z _ _ (by simp only [dadd2F, dadd2Q]; ring))
    (z _ _ (by simp only [dadd2F, dadd2Q]; ring))).neg
  rw [neg_neg] at h5
  refine ⟨_, _, h5, ?_, ?_⟩
  · rw [dadd2X]
    linear_combination (r * dadd2F M N uc vc ud vd + dadd2Q M N uc vc ud vd) * hr
      - 2 * dadd2F M N uc vc ud vd * hc - hX
  · rw [dadd2Y]
    linear_combination -((r * dadd2F M N uc vc ud vd) ^ 2 + r * dadd2F M N uc vc ud vd
        * dadd2Q M N uc vc ud vd + dadd2Q M N uc vc ud vd ^ 2
        - 3 * (c + x₀) * dadd2F M N uc vc ud vd ^ 2) * hr
      + 3 * dadd2F M N uc vc ud vd * dadd2Q M N uc vc ud vd * hc
      - 3 * dadd2F M N uc vc ud vd ^ 2 * hs - hY - dadd2F M N uc vc ud vd ^ 3 * hN

/-- STATUS: if `R`, `A`, `B` are different points and `2R + A + B ≠ O`, it is
`(dadd2X / F^2, dadd2Y / F^3)` with `F = dadd2F ≠ 0`, `M = 3 x₀^2 + a`, `N = 2 y₀`. -/
theorem IsAff.double_add_two {R A B : Pt a b} {x₀ y₀ xc yc xd yd : F} (hR : IsAff R x₀ y₀)
    (hA : IsAff A xc yc) (hB : IsAff B xd yd) (hRA : R ≠ A) (hRB : R ≠ B) (hAB : A ≠ B)
    (h0 : R + R + A + B ≠ 0) :
    ∃ x' y', IsAff (R + R + A + B) x' y' ∧
      x' * dadd2F (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 2
        = dadd2X x₀ (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ∧
      y' * dadd2F (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 3
        = dadd2Y y₀ (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ∧
      dadd2F (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ≠ 0 := by
  obtain ⟨uc, rfl⟩ : ∃ u, xc = x₀ + u := ⟨xc - x₀, by ring⟩
  obtain ⟨vc, rfl⟩ : ∃ v, yc = y₀ + v := ⟨yc - y₀, by ring⟩
  obtain ⟨ud, rfl⟩ : ∃ u, xd = x₀ + u := ⟨xd - x₀, by ring⟩
  obtain ⟨vd, rfl⟩ : ∃ v, yd = y₀ + v := ⟨yd - y₀, by ring⟩
  simp only [add_sub_cancel_left]
  have hF : dadd2F (3 * x₀ ^ 2 + a) (2 * y₀) uc vc ud vd ≠ 0 := by
    intro hF
    apply h0
    refine four_zeros_double hR hA hB hRA hRB hAB (n := 2 * y₀ * uc ^ 2)
      (r := -((3 * x₀ ^ 2 + a) * uc - vc * (2 * y₀)))
      (s := (3 * x₀ ^ 2 + a) * uc ^ 2 + 2 * ((3 * x₀ ^ 2 + a) * uc - vc * (2 * y₀)) * x₀)
      (t := -((3 * x₀ ^ 2 + a) * uc - vc * (2 * y₀)) * x₀ ^ 2 - (3 * x₀ ^ 2 + a) * uc ^ 2 * x₀
        + 2 * y₀ * uc ^ 2 * y₀) ?_ (by ring) (by ring) (by ring)
      (by simp only [dadd2F] at hF; linear_combination hF)
    intro hn hr
    obtain ⟨-, n1, n2, -⟩ := hR.double_add_zero hA hRA.symm
      (hR.on_tangent hA hRA (neg_eq_zero.1 hr))
    exact mul_ne_zero n2 (pow_ne_zero 2 n1) (by linear_combination hn)
  obtain ⟨x', y', h, hx, hy⟩ := (double_add_two_of_ne hR hA hB hRA hRB hAB rfl rfl).2 hF
  exact ⟨x', y', h, hx, hy, hF⟩

/-- STATUS: if `R`, `A`, `B` are different points and `2R + A + B = O`, the denominator is 0 and
the numerators satisfy `X ≠ 0`, `Y^2 = X^3`. -/
theorem IsAff.double_add_two_zero {R A B : Pt a b} {x₀ y₀ xc yc xd yd : F} (hR : IsAff R x₀ y₀)
    (hA : IsAff A xc yc) (hB : IsAff B xd yd) (hRA : R ≠ A) (hRB : R ≠ B) (hAB : A ≠ B)
    (h0 : R + R + A + B = 0) :
    dadd2F (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) = 0 ∧
      dadd2X x₀ (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ≠ 0 ∧
      dadd2Y y₀ (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 2
        = dadd2X x₀ (3 * x₀ ^ 2 + a) (2 * y₀) (xc - x₀) (yc - y₀) (xd - x₀) (yd - y₀) ^ 3 := by
  obtain ⟨uc, rfl⟩ : ∃ u, xc = x₀ + u := ⟨xc - x₀, by ring⟩
  obtain ⟨vc, rfl⟩ : ∃ v, yc = y₀ + v := ⟨yc - y₀, by ring⟩
  obtain ⟨ud, rfl⟩ : ∃ u, xd = x₀ + u := ⟨xd - x₀, by ring⟩
  obtain ⟨vd, rfl⟩ : ∃ v, yd = y₀ + v := ⟨yd - y₀, by ring⟩
  simp only [add_sub_cancel_left]
  obtain ⟨hX, h⟩ := double_add_two_of_ne hR hA hB hRA hRB hAB rfl rfl
  have hF : dadd2F (3 * x₀ ^ 2 + a) (2 * y₀) uc vc ud vd = 0 := by
    by_contra hF
    obtain ⟨_, _, h, -⟩ := h hF
    exact h.ne_zero h0
  have e₁ : vc * ud - vd * uc ≠ 0 := fun h => hR.ne_zero (by
    have := hR.add_three_of_add3N hA hB hRA hRB hAB (by simp only [add3N]; linear_combination h)
    rw [← h0, add_assoc, add_assoc, ← add_assoc R A, this, add_zero])
  have e₂ : (3 * x₀ ^ 2 + a) * ud - vd * (2 * y₀) ≠ 0 := fun h => hA.ne_zero (by
    rw [← h0, add_right_comm, hR.on_tangent hB hRB h, zero_add])
  have e₃ : (3 * x₀ ^ 2 + a) * uc - vc * (2 * y₀) ≠ 0 := fun h => hB.ne_zero (by
    rw [← h0, hR.on_tangent hA hRA h, zero_add])
  rw [hF] at hX
  refine ⟨hF, ?_, ?_⟩
  · simp only [dadd2X, dadd2G, hF]
    simpa using ⟨e₁, ⟨e₁, e₂⟩, e₃⟩
  · simp only [dadd2X, dadd2Y, hF]
    linear_combination -((vc * ud - vd * uc) * dadd2G (3 * x₀ ^ 2 + a) (2 * y₀) uc vc ud vd) ^ 2 * hX

/-- On `y^2 = x^3 + 17`: `(-2, 3) + (-1, 4) + (2, 5) = (43, 282)`, with the denominator 2. -/
example : add3N (-2 : ℤ) 3 (-1) 4 2 5 = 2 ∧ add3X (-2 : ℤ) 3 (-1) 4 2 5 = 43 * 2 ^ 2 ∧
    add3Y (-2 : ℤ) 3 (-1) 4 2 5 = 282 * 2 ^ 3 := by
  decide

end NistP
