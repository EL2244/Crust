import NistP.Spec.Short
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Points over a common denominator

Several points may share one denominator `f`: `Over P f X N` says that the finite point
`P = (x, y)` is held as `X = x f^2`, `N = 2 y f^3`. Points over one denominator are affine points of the
isomorphic curve `y^2 = x^3 + a f^4 x + b f^6`, so they can be added without any `Z` of their own.

Five rules make new facts from old ones: lift, negation, chord, tangent and `2 R + T` in one step. A chord or a tangent
multiplies the denominator by `t = h g`, where `h` is its own denominator and `g` is arbitrary; taking for
`g` the denominators of the other sums of a level puts all results over one denominator. The proofs of long
programs (trees, columns of combs, tables of multiples) are chains of these rules.

Sources: N. Meloni, WAIFI 2007 (additions of points that share `Z`); for `2 R + T` in one step compare
Eisenträger, Lauter, Montgomery, ePrint 2002/112, and Longa, Miri, ePrint 2008/051.
-/
namespace NistP

variable {F : Type*} [Field F] {a b : F}

/-- The finite point `P = (x, y)` is held as `(x f^2, 2 y f^3)`. For `f = 0` this says nothing of use. -/
def Over (P : Pt a b) (f X N : F) : Prop :=
  ∃ x y, IsAff P x y ∧ X = x * f ^ 2 ∧ N = 2 * y * f ^ 3

namespace Over

theorem of_isAff {P : Pt a b} {x y f X N : F} (h : IsAff P x y) (hX : X = x * f ^ 2)
    (hN : N = 2 * y * f ^ 3) : Over P f X N := ⟨x, y, h, hX, hN⟩

theorem ne_zero {P : Pt a b} {f X N : F} (h : Over P f X N) : P ≠ 0 := by
  obtain ⟨x, y, h, -, -⟩ := h
  exact h.ne_zero

theorem congr {P Q : Pt a b} {f X N f' X' N' : F} (h : Over P f X N) (hP : P = Q) (hf : f' = f)
    (hX : X' = X) (hN : N' = N) : Over Q f' X' N' := by
  subst hP hf hX hN; exact h

/-- The same point over `t` times the denominator. -/
theorem lift {P : Pt a b} {f X N f' X' N' : F} (h : Over P f X N) (t : F) (hf : f' = f * t)
    (hX : X' = X * t ^ 2) (hN : N' = N * t ^ 3) : Over P f' X' N' := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  exact ⟨x, y, h, by rw [hX, hf]; ring, by rw [hN, hf]; ring⟩

theorem neg {P : Pt a b} {f X N : F} (h : Over P f X N) : Over (-P) f X (-N) := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  exact ⟨x, -y, h.neg, rfl, by ring⟩

/-- Over a denominator that is not zero the numbers determine the point. -/
theorem point_eq (h2 : (2 : F) ≠ 0) {P Q : Pt a b} {f X N : F} (hf : f ≠ 0) (hP : Over P f X N)
    (hQ : Over Q f X N) : P = Q := by
  obtain ⟨x, y, hP, rfl, rfl⟩ := hP
  obtain ⟨x', y', hQ, hx, hy⟩ := hQ
  have ex : x = x' := mul_right_cancel₀ (pow_ne_zero 2 hf) hx
  have ey : y = y' := mul_left_cancel₀ h2 (mul_right_cancel₀ (pow_ne_zero 3 hf) hy)
  subst ex ey
  exact hP.point_eq hQ

/-- The curve's equation over a denominator. -/
theorem eqn {P : Pt a b} {f X N : F} (h : Over P f X N) :
    N ^ 2 = 4 * (X ^ 3 + a * f ^ 4 * X + b * f ^ 6) := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  linear_combination 4 * f ^ 6 * h.eqn

variable [DecidableEq F]

/-- The denominator of a chord vanishes exactly if the two points are equal or opposite. -/
theorem sub_ne_zero_iff {P Q : Pt a b} {f X₁ N₁ X₂ N₂ : F} (hf : f ≠ 0) (h₁ : Over P f X₁ N₁)
    (h₂ : Over Q f X₂ N₂) : X₁ - X₂ ≠ 0 ↔ P - Q ≠ 0 ∧ P + Q ≠ 0 := by
  obtain ⟨x₁, y₁, h₁, rfl, rfl⟩ := h₁
  obtain ⟨x₂, y₂, h₂, rfl, rfl⟩ := h₂
  rw [← sub_mul, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero, ne_eq, h₁.x_eq_iff h₂, not_or, ne_eq,
    ne_eq, ne_eq, add_eq_zero_iff_eq_neg]
  simp [hf]

/-- The denominator of a tangent vanishes exactly if the point has order two. -/
theorem n_ne_zero_iff {P : Pt a b} {f X N : F} (hf : f ≠ 0) (h : Over P f X N) :
    N ≠ 0 ↔ P + P ≠ 0 := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  rw [ne_eq, ne_eq, h.add_self_eq_zero_iff, mul_eq_zero]
  simp [hf]

/-- The chord rule over common denominators. `t = (X₁ - X₂) g` is the factor of the denominator, and
`M = (N₁ - N₂) g` is twice the slope times the new denominator. The second part is the numerator
`3 X^2 + a f^4` of the tangent's slope at the sum, read off the chord. -/
theorem chord (h2 : (2 : F) ≠ 0) {P Q : Pt a b} {f X₁ N₁ X₂ N₂ f' X N : F} (h₁ : Over P f X₁ N₁)
    (h₂ : Over Q f X₂ N₂) (g t M : F) (hf' : f' ≠ 0) (hf : f' = f * t) (ht : t = (X₁ - X₂) * g)
    (hM : M = (N₁ - N₂) * g) (hX : 4 * X = M ^ 2 - 4 * (X₁ + X₂) * t ^ 2)
    (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    Over (P + Q) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * ((X - X₁ * t ^ 2) * (X - X₂ * t ^ 2)) - M * N := by
  obtain ⟨x₁, y₁, h₁, rfl, rfl⟩ := h₁
  obtain ⟨x₂, y₂, h₂, rfl, rfl⟩ := h₂
  have hx : x₁ - x₂ ≠ 0 := by
    intro h; apply hf'; rw [hf, ht, ← sub_mul, h]; ring
  obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x₂) = y₁ - y₂ := ⟨(y₁ - y₂) / (x₁ - x₂), div_mul_cancel₀ _ hx⟩
  have hm : M = 2 * l * f' := by
    rw [hM, hf, ht]; linear_combination -2 * f ^ 3 * g * hl
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have eX : X = (l ^ 2 - x₁ - x₂) * f' ^ 2 := by
    apply mul_left_cancel₀ h4; rw [hX, hm, hf]; ring
  have eN : N = 2 * (l * (x₁ - (l ^ 2 - x₁ - x₂)) - y₁) * f' ^ 3 := by
    rw [hN, eX, hm, hf]; ring
  refine ⟨⟨_, _, h₁.add h₂ (sub_ne_zero.1 hx) hl, eX, eN⟩, ?_⟩
  have ha : a = l * (y₁ + y₂) - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) := by
    apply mul_left_cancel₀ hx
    linear_combination h₂.eqn - h₁.eqn - (y₁ + y₂) * hl
  have hy : y₂ = y₁ - l * (x₁ - x₂) := by linear_combination hl
  rw [eN, eX, hm, hf, ha, hy]; ring

/-- The tangent rule over common denominators. `L₂` is twice the numerator `3 X₁^2 + a f^4`, `t = N₁ g` is the factor
of the denominator and `M = L₂ g` is twice the slope times the new denominator. -/
theorem tangent (h2 : (2 : F) ≠ 0) {P : Pt a b} {f X₁ N₁ L₂ f' X N : F} (h₁ : Over P f X₁ N₁)
    (hL : 2 * (3 * X₁ ^ 2 + a * f ^ 4) = L₂) (g t M : F) (hf' : f' ≠ 0) (hf : f' = f * t)
    (ht : t = N₁ * g) (hM : M = L₂ * g) (hX : 4 * X = M ^ 2 - 8 * X₁ * t ^ 2)
    (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    Over (P + P) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * (X - X₁ * t ^ 2) ^ 2 - M * N := by
  obtain ⟨x₁, y₁, h₁, rfl, rfl⟩ := h₁
  have hy : 2 * y₁ ≠ 0 := by
    intro h; apply hf'; rw [hf, ht, h]; ring
  obtain ⟨l, hl⟩ : ∃ l, l * (2 * y₁) = 3 * x₁ ^ 2 + a :=
    ⟨(3 * x₁ ^ 2 + a) / (2 * y₁), div_mul_cancel₀ _ hy⟩
  have hm : M = 2 * l * f' := by
    rw [hM, hf, ht, ← hL]; linear_combination -2 * f ^ 4 * g * hl
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have eX : X = (l ^ 2 - 2 * x₁) * f' ^ 2 := by
    apply mul_left_cancel₀ h4; rw [hX, hm, hf]; ring
  have eN : N = 2 * (l * (x₁ - (l ^ 2 - 2 * x₁)) - y₁) * f' ^ 3 := by
    rw [hN, eX, hm, hf]; ring
  refine ⟨⟨_, _, h₁.double hy hl, eX, eN⟩, ?_⟩
  have ha : a = l * (2 * y₁) - 3 * x₁ ^ 2 := by linear_combination -hl
  rw [eN, eX, hm, hf, ha]; ring

omit [DecidableEq F] in
/-- The tangent's numerator over `t` times the denominator. -/
theorem lift_tangent {f X L₂ f' X' : F} (hL : 2 * (3 * X ^ 2 + a * f ^ 4) = L₂) (t : F)
    (hf : f' = f * t) (hX : X' = X * t ^ 2) : 2 * (3 * X' ^ 2 + a * f' ^ 4) = L₂ * t ^ 4 := by
  rw [← hL, hf, hX]; ring

private theorem twice_add_aff (h2 : (2 : F) ≠ 0) {R T : Pt a b} {x y x₁ y₁ E : F} (hR : IsAff R x y)
    (hT : IsAff T x₁ y₁) (hE : E = (2 * y₁ - 2 * y) ^ 2 - 4 * (x₁ - x) ^ 2 * (x₁ + 2 * x)) :
    (E ≠ 0 ↔ T - R ≠ 0 ∧ R + R + T ≠ 0) ∧ (E ≠ 0 → ∀ k, k = (2 * y₁ - 2 * y) * E
      + 4 * (x₁ - x) ^ 3 * (2 * y) → Over (R + R + T) E (x₁ * E ^ 2 + 4 * (x₁ - x) * (2 * y) * k)
        (2 * k * (2 * (2 * y) * (k + 4 * (x₁ - x) ^ 3 * (2 * y)) + E ^ 2) - 2 * y₁ * E ^ 3)) := by
  by_cases hx : x₁ = x
  · subst hx
    rcases (hT.x_eq_iff hR).1 rfl with e | e
    · subst e
      obtain ⟨-, rfl⟩ := hR.unique hT
      have : E = 0 := by rw [hE]; ring
      simp [this]
    · have hy : y₁ = -y := (hT.unique (e ▸ hR.neg)).2
      subst hy e
      have e4 : E = (2 * (2 * y)) ^ 2 := by rw [hE]; ring
      have hs : R + R + -R = R := by abel
      rw [hs]
      refine ⟨?_, fun _ k hk => ⟨_, _, hR, by ring, by rw [hk, e4]; ring⟩⟩
      have : -R - R = -(R + R) := by abel
      rw [this, neg_ne_zero, ne_eq (R + R), hR.add_self_eq_zero_iff, e4]
      simp [h2, hR.ne_zero]
  · have hx' := sub_ne_zero.2 hx
    obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x) = y₁ - y := ⟨(y₁ - y) / (x₁ - x), div_mul_cancel₀ _ hx'⟩
    have hS := hT.add hR hx hl
    obtain rfl : y₁ = y + l * (x₁ - x) := by linear_combination -hl
    have eE : E = (2 * (x₁ - x)) ^ 2 * (l ^ 2 - x₁ - x - x) := by rw [hE]; ring
    have hne : E ≠ 0 ↔ l ^ 2 - x₁ - x ≠ x := by
      rw [eE, mul_ne_zero_iff, sub_ne_zero]; simp [h2, hx']
    constructor
    · rw [hne, ne_eq, hS.x_eq_iff hR, not_or]
      have h₁ : T - R ≠ 0 := fun h => hx ((hT.x_eq_iff hR).2 (Or.inl (sub_eq_zero.1 h)))
      have h₃ : ¬ T + R = R := fun h => hT.ne_zero (by simpa using h)
      have h₄ : T + R = -R ↔ R + R + T = 0 := by
        rw [← add_eq_zero_iff_eq_neg, show T + R + R = R + R + T by abel]
      simp only [h₁, h₃, h₄, not_false_eq_true, true_and, ne_eq]
    · intro h0 k hk
      have hD := hne.1 h0
      obtain ⟨m, hm⟩ : ∃ m, m * (l ^ 2 - x₁ - x - x) =
          l * (x₁ - (l ^ 2 - x₁ - x)) - (y + l * (x₁ - x)) - y :=
        ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 hD)⟩
      have hQ := hS.add hR hD hm
      have hn : 2 * y = -(l + m) * (l ^ 2 - x₁ - x - x) := by linear_combination hm
      refine ⟨_, _, show T + R + R = R + R + T by abel ▸ hQ, ?_, ?_⟩
      · rw [hk, mul_add 2 y, hn, eE]; ring
      · have : ∀ u v : F, 2 * (u - (v - (y + l * (x₁ - x)))) = 2 * u - 2 * v + 2 * y + 2 * (l * (x₁ - x)) :=
          fun u v => by ring
        rw [this, hk, mul_add 2 y, hn, eE]; ring

/-- The denominator of `2 R + T` in one step vanishes exactly if `T = R` or `T = -2 R`. -/
theorem twice_add_ne_zero_iff (h2 : (2 : F) ≠ 0) {R T : Pt a b} {f X N X₁ N₁ : F} (hf : f ≠ 0)
    (hR : Over R f X N) (hT : Over T f X₁ N₁) :
    (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X) ≠ 0 ↔ T - R ≠ 0 ∧ R + R + T ≠ 0 := by
  obtain ⟨x, y, hR, rfl, rfl⟩ := hR
  obtain ⟨x₁, y₁, hT, rfl, rfl⟩ := hT
  rw [← (twice_add_aff h2 hR hT rfl).1,
    show (2 * y₁ * f ^ 3 - 2 * y * f ^ 3) ^ 2 - 4 * (x₁ * f ^ 2 - x * f ^ 2) ^ 2 * (x₁ * f ^ 2 + 2 * (x * f ^ 2))
      = ((2 * y₁ - 2 * y) ^ 2 - 4 * (x₁ - x) ^ 2 * (x₁ + 2 * x)) * f ^ 6 by ring, mul_ne_zero_iff]
  simp [hf]

/-- `2 R + T` in one step, without `R + T`: the denominator grows by `t = E g`, and the difference of the
x-coordinates is no factor of it, so that `T = -R` is no exception. -/
theorem twice_add (h2 : (2 : F) ≠ 0) {R T : Pt a b} {f X N X₁ N₁ f' X' N' : F} (hR : Over R f X N)
    (hT : Over T f X₁ N₁) (E g k : F) (hf' : f' ≠ 0) (hf : f' = f * (E * g))
    (hE : E = (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X))
    (hk : k = (N₁ - N) * E + 4 * (X₁ - X) ^ 3 * N)
    (hX : X' = (X₁ * E ^ 2 + 4 * (X₁ - X) * N * k) * g ^ 2)
    (hN : N' = (2 * k * (2 * N * (k + 4 * (X₁ - X) ^ 3 * N) + E ^ 2) - N₁ * E ^ 3) * g ^ 3) :
    Over (R + R + T) f' X' N' := by
  obtain ⟨x, y, hR, rfl, rfl⟩ := hR
  obtain ⟨x₁, y₁, hT, rfl, rfl⟩ := hT
  obtain ⟨E₀, e₀⟩ : ∃ E₀, E₀ = (2 * y₁ - 2 * y) ^ 2 - 4 * (x₁ - x) ^ 2 * (x₁ + 2 * x) := ⟨_, rfl⟩
  have eE : E = E₀ * f ^ 6 := by rw [hE, e₀]; ring
  have h0 : E₀ ≠ 0 := fun h => hf' (by rw [hf, eE, h]; ring)
  refine ((twice_add_aff h2 hR hT e₀).2 h0 _ rfl).lift (f ^ 7 * g) ?_ ?_ ?_
  · rw [hf, eE]; ring
  · rw [hX, hk, eE]; ring
  · rw [hN, hk, eE]; ring

end Over
end NistP
