import NistP.Formulas.Line
import NistP.Formulas.Over
import NistP.Formulas.Repr
import NistP.Formulas.Doubling.Repr

/-!
# The formulas of the overview

The identities and programs in the form in which the first page of the note prints them: the sum of a pair at the
scale of a level, the identity for the next tangent, the doubling in tangent coordinates with eight and with seven
multiplications, and the slope plane, whose points are the isomorphism classes of curves with a point up to sign.
-/
namespace NistP.Overview

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- STATUS: Let `Q = h l ≠ 0` with `h = x₂ - x₁`. The six products `m, m², (x₁ + x₂) Q², x₁ Q², m (..), y₁ Q³` give
the sum of two affine points at the scale `Q`. -/
theorem sum_at_scale {P₁ P₂ : Pt a b} {x₁ y₁ x₂ y₂ l Q m X Y : F} (h₁ : IsAff P₁ x₁ y₁) (h₂ : IsAff P₂ x₂ y₂)
    (hQ : Q = (x₂ - x₁) * l) (h0 : Q ≠ 0) (hm : m = (y₂ - y₁) * l) (hX : X = m ^ 2 - (x₁ + x₂) * Q ^ 2)
    (hY : Y = m * (x₁ * Q ^ 2 - X) - y₁ * Q ^ 3) : Rep.jac (P₁ + P₂) X Y Q := by
  have hx : x₂ - x₁ ≠ 0 := fun h => h0 (by rw [hQ, h, zero_mul])
  obtain ⟨s, hs⟩ : ∃ s, s * (x₂ - x₁) = y₂ - y₁ := ⟨(y₂ - y₁) / (x₂ - x₁), div_mul_cancel₀ _ hx⟩
  have em : m = s * Q := by rw [hm, hQ, ← hs]; ring
  refine ⟨_, _, h₁.add h₂ (sub_ne_zero.1 hx).symm (l := s) (by linear_combination -hs), h0, ?_, ?_⟩
  · rw [hX, em]; ring
  · rw [hY, hX, em]; ring

/-- The coordinates of `2 P` from a slope `l` of the tangent at `P`. -/
theorem double_eq {P : Pt a b} {x y x' y' l : F} (h : IsAff P x y) (h' : IsAff (P + P) x' y')
    (hl : l * (2 * y) = 3 * x ^ 2 + a) : x' = l ^ 2 - 2 * x ∧ y' = l * (x - x') - y := by
  obtain ⟨rfl, rfl⟩ := h'.unique (h.double (h.two_mul_y_ne h'.ne_zero) hl)
  exact ⟨rfl, rfl⟩

/-- STATUS: If the tangent at `P = (x, y)` has slope `l` and `2 P = (x', y')`, then
`3 x'² + a = (x - x')² - 2 l y'`. -/
theorem next_tangent {P : Pt a b} {x y x' y' l : F} (h : IsAff P x y) (h' : IsAff (P + P) x' y')
    (hl : l * (2 * y) = 3 * x ^ 2 + a) : 3 * x' ^ 2 + a = (x - x') ^ 2 - 2 * l * y' := by
  obtain ⟨ex, ey⟩ := double_eq h h' hl
  rw [ey, ex]; linear_combination -hl

/-- STATUS: The doubling in tangent coordinates with the true sign gives `2 P` on every curve, with `N'` from two
products or from one. -/
theorem tangent_double (h2 : (2 : F) ≠ 0) {P : Pt a b} {X N Z L g v D X' N' L' Z' : F} (h : Rep.jacL P X N Z L)
    (hP : P + P ≠ 0) (hg : g = N ^ 2) (hv : v = g * X) (hD : D = 3 * v - L ^ 2) (hX : X' = L ^ 2 - 2 * v)
    (hN : N' = 2 * L * D - g ^ 2 ∨ N' = (L + D - g) * (L + D + g) - L ^ 2 - D ^ 2) (hL : L' = D ^ 2 - L * N')
    (hZ : Z' = N * Z) : Rep.jacL (P + P) X' N' Z' L' := by
  have hN : N' = 2 * L * D - g ^ 2 := by
    rcases hN with e | e
    · exact e
    · rw [e]; ring
  obtain ⟨x, y, h, hz, ex, en, el⟩ := h
  have z0 : Z' ≠ 0 := by
    rw [hZ, en]; exact mul_ne_zero (mul_ne_zero (h.two_mul_y_ne hP) (pow_ne_zero _ hz)) hz
  obtain ⟨⟨x', y', h', eX, eN⟩, eL⟩ := Over.tangent h2 (f := Z) (L₂ := 2 * L) (f' := Z') (X := X') (N := N')
    ⟨x, y, h, ex, en⟩ (by rw [el]) 1 N (2 * L) z0 (by rw [hZ]; ring) (by ring) (by ring)
    (by rw [hX, hv, hg]; ring) (by rw [hN, hD, hX, hv, hg]; ring)
  refine ⟨x', y', h', z0, eX, eN, mul_left_cancel₀ h2 ?_⟩
  rw [eL, hL, hD, hX, hv, hg]; ring

/-! ## The slope plane -/

/-- STATUS: Let `P, 2 P, 4 P` be finite, with tangent slopes `l₀, l₁` at `P` and `2 P`. Then `l₀ + l₁ = 0` exactly
if `3 P = 0`. -/
theorem slope_sum_eq_zero_iff {P : Pt a b} {x₀ y₀ x₁ y₁ l₀ l₁ : F} (h₀ : IsAff P x₀ y₀) (h₁ : IsAff (P + P) x₁ y₁)
    (h4 : P + P + (P + P) ≠ 0) (s₀ : l₀ * (2 * y₀) = 3 * x₀ ^ 2 + a) (s₁ : l₁ * (2 * y₁) = 3 * x₁ ^ 2 + a) :
    l₀ + l₁ = 0 ↔ P + P + P = 0 := by
  have e : (l₀ + l₁) * (2 * y₁) = (x₀ - x₁) ^ 2 := by linear_combination s₁ + next_tangent h₀ h₁ s₀
  have hy := h₁.two_mul_y_ne h4
  have k : l₀ + l₁ = 0 ↔ x₁ = x₀ := by
    rw [← mul_eq_zero_iff_right hy, e, pow_eq_zero_iff two_ne_zero, sub_eq_zero, eq_comm]
  rw [k, h₁.x_eq_iff h₀, ← eq_neg_iff_add_eq_zero, add_eq_left]
  exact or_iff_right h₀.ne_zero

/-- STATUS: Let `x₀, x₁, x₂` be the abscissas of `P, 2 P, 4 P`, `s ≠ 0` the sum of the tangent slopes at `P` and
`2 P`, `t = (x₀ - x₁) / s` and `e = (x₁ - x₂) / s`. Then `(e, t, s)` is the state of `P` on the slope plane at scale
one, `2 y(2 P) = s t²` and `2 y(4 P) = s (s e - (t + e)²)`. -/
theorem plane_of_slopes {P : Pt a b} {x₀ y₀ x₁ y₁ x₂ y₂ l₀ l₁ s t e : F} (h₀ : IsAff P x₀ y₀)
    (h₁ : IsAff (P + P) x₁ y₁) (h₂ : IsAff (P + P + (P + P)) x₂ y₂) (s₀ : l₀ * (2 * y₀) = 3 * x₀ ^ 2 + a)
    (s₁ : l₁ * (2 * y₁) = 3 * x₁ ^ 2 + a) (hs : s = l₀ + l₁) (h0 : s ≠ 0) (ht : s * t = x₀ - x₁)
    (he : s * e = x₁ - x₂) :
    Rep.plane P e t s 1 ∧ 2 * y₁ = s * t ^ 2 ∧ 2 * y₂ = s * (s * e - (t + e) ^ 2) := by
  obtain ⟨a₁, b₁⟩ := double_eq h₀ h₁ s₀
  obtain ⟨a₂, b₂⟩ := double_eq h₁ h₂ s₁
  have y1 : 2 * y₁ = s * t ^ 2 := mul_left_cancel₀ h0 (by
    linear_combination 2 * y₁ * hs + s₁ + next_tangent h₀ h₁ s₀ - (x₀ - x₁ + s * t) * ht)
  have d : l₀ - l₁ = 2 * t + e := mul_left_cancel₀ h0 (by
    linear_combination (l₀ - l₁) * hs - a₁ + a₂ - 2 * ht - he)
  have l0 : s + e + 2 * t = 2 * l₀ := by linear_combination hs - d
  have l1 : s - e - 2 * t = 2 * l₁ := by linear_combination hs + d
  have y0 : 2 * y₀ = s * t * (s + e + t) := by
    linear_combination 2 * b₁ - y1 - 2 * l₀ * ht - s * t * l0
  refine ⟨⟨x₀, y₀, h₀, one_ne_zero, ?_, ?_, ?_⟩, y1, ?_⟩
  · rw [l0]; linear_combination 4 * a₁ - 4 * ht
  · linear_combination y0
  · rw [l0, ← y0]; linear_combination -2 * s₀
  · linear_combination 2 * b₂ - y1 - 2 * l₁ * he - s * e * l1

/-- STATUS: Every point with `3 P ≠ 0` and `4 P ≠ 0` has a state on the slope plane. -/
theorem exists_plane {P : Pt a b} (h3 : P + P + P ≠ 0) (h4 : P + P + (P + P) ≠ 0) :
    ∃ e t s, Rep.plane P e t s 1 := by
  have h2 : P + P ≠ 0 := fun z => h4 (by rw [z, add_zero])
  obtain ⟨x₀, y₀, h₀⟩ := exists_isAff (P := P) fun z => h2 (by rw [z, add_zero])
  obtain ⟨x₁, y₁, h₁⟩ := exists_isAff h2
  obtain ⟨x₂, y₂, h₂⟩ := exists_isAff h4
  have s₀ := div_mul_cancel₀ (3 * x₀ ^ 2 + a) (h₀.two_mul_y_ne h2)
  have s₁ := div_mul_cancel₀ (3 * x₁ ^ 2 + a) (h₁.two_mul_y_ne h4)
  have h0 := mt (slope_sum_eq_zero_iff h₀ h₁ h4 s₀ s₁).1 h3
  exact ⟨_, _, _, (plane_of_slopes h₀ h₁ h₂ s₀ s₁ rfl h0 (mul_div_cancel₀ _ h0) (mul_div_cancel₀ _ h0)).1⟩

omit [DecidableEq F] in
/-- STATUS: A point has at most one state on the slope plane at a given scale. -/
theorem plane_unique (h2 : (2 : F) ≠ 0) {P : Pt a b} {e t s e' t' s' k : F} (h : Rep.plane P e t s k)
    (h' : Rep.plane P e' t' s' k) : e' = e ∧ t' = t ∧ s' = s := by
  obtain ⟨x, y, p, hk, c₁, c₂, c₃⟩ := h
  obtain ⟨_, _, p', -, d₁, d₂, d₃⟩ := h'
  obtain ⟨rfl, rfl⟩ := p.unique p'
  have hy : 2 * y * k ^ 3 ≠ 0 := fun z => by
    have z' := (mul_eq_zero.1 z).resolve_right (pow_ne_zero _ hk)
    rw [← c₂, z, zero_mul] at c₃
    exact mul_ne_zero (mul_ne_zero h2 (p.tangent_ne z')) (pow_ne_zero _ hk) c₃
  have el : s' + e' + 2 * t' = s + e + 2 * t :=
    mul_left_cancel₀ hy (by linear_combination c₃ - d₃ + (s' + e' + 2 * t') * d₂ - (s + e + 2 * t) * c₂)
  have est : s' * t' = s * t := mul_left_cancel₀ (mul_ne_zero h2 h2) (by
    linear_combination c₁ - d₁ - (s' + e' + 2 * t' + (s + e + 2 * t)) * el)
  have st0 : s * t ≠ 0 := fun z => hy (by rw [c₂, z, zero_mul])
  have em : s' + e' + t' = s + e + t :=
    mul_left_cancel₀ st0 (by linear_combination c₂ - d₂ - (s' + e' + t') * est)
  have et : t' = t := by linear_combination el - em
  have es : s' = s := mul_right_cancel₀ (right_ne_zero_of_mul st0) (by rw [← est, et])
  exact ⟨by linear_combination em - et - es, et, es⟩

omit [DecidableEq F] in
/-- STATUS: Two curves with points that have states on the slope plane have the same projective point `(e : t : s)`
exactly if a map `(x, y) ↦ (c² x, c³ y)` carries one curve with its point to the other. (`c = -1` is `P ↦ -P`.) -/
theorem plane_eq_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {a' b' : F} {P : Pt a b} {P' : Pt a' b'}
    {x y x' y' e t s k e' t' s' k' : F} (p : IsAff P x y) (p' : IsAff P' x' y') (h : Rep.plane P e t s k)
    (h' : Rep.plane P' e' t' s' k') :
    (∃ u, u ≠ 0 ∧ e' = u * e ∧ t' = u * t ∧ s' = u * s) ↔
      ∃ c, c ≠ 0 ∧ a' = a * c ^ 4 ∧ b' = b * c ^ 6 ∧ x' = c ^ 2 * x ∧ y' = c ^ 3 * y := by
  obtain ⟨_, _, q, hk, c₁, c₂, c₃⟩ := h
  obtain ⟨rfl, rfl⟩ := p.unique q
  constructor
  · rintro ⟨u, hu, rfl, rfl, rfl⟩
    obtain ⟨_, _, q', hk', d₁, d₂, d₃⟩ := h'
    obtain ⟨rfl, rfl⟩ := p'.unique q'
    obtain ⟨c, hc⟩ : ∃ c, c * k' = u * k := ⟨u * k / k', div_mul_cancel₀ _ hk'⟩
    have c0 : c ≠ 0 := fun z => mul_ne_zero hu hk (by rw [← hc, z, zero_mul])
    have h12 : (12 : F) ≠ 0 := by
      have : (12 : F) = 2 * 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
    have pw : ∀ n : ℕ, c ^ n * k' ^ n = u ^ n * k ^ n := fun n => by rw [← mul_pow, hc, mul_pow]
    have ex : x' = c ^ 2 * x := mul_left_cancel₀ (mul_ne_zero h12 (pow_ne_zero 2 hk')) (by
      linear_combination d₁ - u ^ 2 * c₁ - 12 * x * pw 2)
    have ey : y' = c ^ 3 * y := mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 3 hk')) (by
      linear_combination d₂ - u ^ 3 * c₂ - 2 * y * pw 3)
    have ea : 3 * x' ^ 2 + a' = c ^ 4 * (3 * x ^ 2 + a) :=
      mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 4 hk')) (by
        linear_combination d₃ - u ^ 4 * c₃ - 2 * (3 * x ^ 2 + a) * pw 4)
    have ea' : a' = a * c ^ 4 := by rw [ex] at ea; linear_combination ea
    refine ⟨c, c0, ea', ?_, ex, ey⟩
    have e' := p'.eqn
    rw [ex, ey, ea'] at e'
    linear_combination c ^ 6 * p.eqn - e'
  · rintro ⟨c, hc, rfl, rfl, rfl, rfl⟩
    have hk' : k' ≠ 0 := by obtain ⟨_, _, -, z, -⟩ := h'; exact z
    obtain ⟨u, hu⟩ : ∃ u, u * k = c * k' := ⟨c * k' / k, div_mul_cancel₀ _ hk⟩
    have pw : ∀ n : ℕ, u ^ n * k ^ n = c ^ n * k' ^ n := fun n => by rw [← mul_pow, hu, mul_pow]
    refine ⟨u, fun z => mul_ne_zero hc hk' (by rw [← hu, z, zero_mul]),
      plane_unique h2 ⟨_, _, p', hk', ?_, ?_, ?_⟩ h'⟩
    · linear_combination u ^ 2 * c₁ - 12 * x * pw 2
    · linear_combination u ^ 3 * c₂ - 2 * y * pw 3
    · linear_combination u ^ 4 * c₃ - 2 * (3 * x ^ 2 + a) * pw 4

end NistP.Overview
