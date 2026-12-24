import NistP.Formulas.LaneRep

/-!
# What the rules of `Over` give in the exceptional cases

A triple `(X, N, f)` that a chain of doublings and additions hands on is of one of three kinds: a finite point
(`Over`, `f ≠ 0`), the point at infinity in a form that further doublings keep (`f = 0`, `N^2 = 4 X^3`,
`X ≠ 0`), or `(0, 0, 0)`, which says nothing and stays. `OverO` is one of the first two, `Lost` the third, and
`Flat` is the second or the third (`f = 0`, `N^2 = 4 X^3`).
The rules below have the equations of `Over.tangent`, `Over.chord` and `Over.twice_add` as hypotheses.
`Lost` and `Flat` take a point that they do not use, and some rules an argument `(_ : True)`, so that all rules of a
step have one shape for the generator. That `(s^2, 2 s^3, 0)` stands for infinity in Jacobian coordinates is standard;
we know no source for the case analysis.
-/
namespace NistP

variable {F : Type*} [Field F] {a b : F} {P Q : Pt a b}

/-- `P` is finite and held over `f ≠ 0`, or it is the point at infinity, held as `(s^2, 2 s^3, 0)`, `s ≠ 0`. -/
def OverO (P : Pt a b) (f X N : F) : Prop :=
  (f ≠ 0 ∧ Over P f X N) ∨ (P = 0 ∧ X ≠ 0 ∧ f = 0 ∧ N ^ 2 = 4 * X ^ 3)

/-- All three numbers are zero, where the point `P` was wanted. -/
def Lost (_ : Pt a b) (f X N : F) : Prop := f = 0 ∧ X = 0 ∧ N = 0

/-- A point of the cusp `N^2 = 4 X^3` over the denominator zero. -/
def Flat (_ : Pt a b) (f X N : F) : Prop := f = 0 ∧ N ^ 2 = 4 * X ^ 3

private theorem four_ne (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have : (4 : F) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h2 h2

variable {f X N f' X' N' X₁ N₁ X₂ N₂ L₂ : F}

theorem Over.toO (h : Over P f X N) (hf : f ≠ 0) : OverO P f X N := Or.inl ⟨hf, h⟩

/-- Over the denominator zero a finite point is `(0, 0)`. -/
theorem Over.lost (h : Over P f X N) (hf : f = 0) : Lost P f X N := by
  obtain ⟨x, y, -, rfl, rfl⟩ := h
  exact ⟨hf, by rw [hf]; ring, by rw [hf]; ring⟩

namespace Lost

theorem flat (h : Lost P f X N) : Flat P f X N := ⟨h.1, by rw [h.2.1, h.2.2]; ring⟩

theorem congr (h : Lost P f X N) (_ : P = Q) (hf : f' = f) (hX : X' = X) (hN : N' = N) :
    Lost Q f' X' N' := ⟨hf ▸ h.1, hX ▸ h.2.1, hN ▸ h.2.2⟩

theorem neg (h : Lost P f X N) : Lost (-P) f X (-N) := ⟨h.1, h.2.1, by rw [h.2.2, neg_zero]⟩

theorem lift (h : Lost P f X N) (t : F) (hf : f' = f * t) (hX : X' = X * t ^ 2)
    (hN : N' = N * t ^ 3) : Lost P f' X' N' :=
  ⟨by rw [hf, h.1, zero_mul], by rw [hX, h.2.1, zero_mul], by rw [hN, h.2.2, zero_mul]⟩

theorem unlift (h : Lost P f' X' N') (t : F) (ht : t ≠ 0) (hf : f' = f * t) (hX : X' = X * t ^ 2)
    (hN : N' = N * t ^ 3) : Lost P f X N :=
  ⟨(mul_eq_zero.1 (hf ▸ h.1)).resolve_right ht,
    (mul_eq_zero.1 (hX ▸ h.2.1)).resolve_right (pow_ne_zero 2 ht),
    (mul_eq_zero.1 (hN ▸ h.2.2)).resolve_right (pow_ne_zero 3 ht)⟩

end Lost

theorem Flat.lift (h : Flat P f X N) (t : F) (hf : f' = f * t) (hX : X' = X * t ^ 2)
    (hN : N' = N * t ^ 3) : Flat P f' X' N' :=
  ⟨by rw [hf, h.1, zero_mul], by rw [hX, hN]; linear_combination t ^ 6 * h.2⟩

theorem Flat.congr (h : Flat P f X N) (_ : P = Q) (hf : f' = f) (hX : X' = X) (hN : N' = N) :
    Flat Q f' X' N' := by
  subst hf hX hN; exact h

theorem Flat.neg (h : Flat P f X N) : Flat (-P) f X (-N) := ⟨h.1, by rw [← h.2]; ring⟩

theorem Flat.unlift (h : Flat P f' X' N') (t : F) (ht : t ≠ 0) (hf : f' = f * t) (hX : X' = X * t ^ 2)
    (hN : N' = N * t ^ 3) : Flat P f X N := by
  refine ⟨(mul_eq_zero.1 (hf ▸ h.1)).resolve_right ht, mul_right_cancel₀ (pow_ne_zero 6 ht) ?_⟩
  have := h.2
  rw [hN, hX] at this
  linear_combination this

namespace OverO

theorem congr (h : OverO P f X N) (hP : P = Q) (hf : f' = f) (hX : X' = X) (hN : N' = N) :
    OverO Q f' X' N' := by
  subst hP hf hX hN; exact h

theorem neg (h : OverO P f X N) : OverO (-P) f X (-N) := by
  rcases h with ⟨hf, h⟩ | ⟨hP, hX, hf, h⟩
  · exact Or.inl ⟨hf, h.neg⟩
  · exact Or.inr ⟨by rw [hP]; rfl, hX, hf, by rw [← h]; ring⟩

theorem lift (h : OverO P f X N) (t : F) (ht : t ≠ 0) (hf : f' = f * t) (hX : X' = X * t ^ 2)
    (hN : N' = N * t ^ 3) : OverO P f' X' N' := by
  rcases h with ⟨h0, h⟩ | ⟨hP, h0, hz, h⟩
  · exact Or.inl ⟨hf ▸ mul_ne_zero h0 ht, h.lift t hf hX hN⟩
  · exact Or.inr ⟨hP, hX ▸ mul_ne_zero h0 (pow_ne_zero 2 ht), by rw [hf, hz, zero_mul],
      by rw [hN, hX]; linear_combination t ^ 6 * h⟩

theorem unlift (h : OverO P f' X' N') (t : F) (ht : t ≠ 0) (hf : f' = f * t) (hX : X' = X * t ^ 2)
    (hN : N' = N * t ^ 3) : OverO P f X N := by
  rcases h with ⟨h0, h⟩ | ⟨hP, h0, hz, h⟩
  · exact Or.inl ⟨left_ne_zero_of_mul (hf ▸ h0), h.unlift t ht hf hX hN⟩
  · refine Or.inr ⟨hP, left_ne_zero_of_mul (hX ▸ h0), (mul_eq_zero.1 (hf ▸ hz)).resolve_right ht, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 6 ht)
    rw [hN, hX] at h
    linear_combination h

/-- The form of the point at infinity. -/
theorem infinity (h : OverO P f X N) (hP : P = 0) : X ≠ 0 ∧ f = 0 ∧ N ^ 2 = 4 * X ^ 3 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd hP h.ne_zero
  · exact h

theorem flat (h : OverO P f X N) (hP : P = 0) : Flat P f X N := (h.infinity hP).2

theorem eqn (h : OverO P f X N) : N ^ 2 = 4 * (X ^ 3 + a * f ^ 4 * X + b * f ^ 6) := by
  rcases h with ⟨-, h⟩ | ⟨-, -, hf, h⟩
  · exact h.eqn
  · rw [h, hf]; ring

theorem den_from_tangent (hR : OverO P f X N) (hT : Over Q f X₁ N₁)
    (hL : 2 * (3 * X ^ 2 + a * f ^ 4) = L₂) :
    2 * (X₁ - X) * L₂ - 2 * N * (N₁ - N) = (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X) := by
  linear_combination hR.eqn - hT.eqn - 2 * (X₁ - X) * hL

end OverO

variable [DecidableEq F]

/-- STATUS: a doubling that takes the tangent's numerator has no exceptional case: a point of order two goes to
the point at infinity in the form `(s^2, 2 s^3, 0)`, and that form goes to itself. -/
theorem OverO.tangent (h2 : (2 : F) ≠ 0) (h₁ : OverO P f X₁ N₁)
    (hL : 2 * (3 * X₁ ^ 2 + a * f ^ 4) = L₂) (g t M : F) (hg : g ≠ 0) (hf : f' = f * t)
    (ht : t = N₁ * g) (hM : M = L₂ * g) (hX : 4 * X = M ^ 2 - 8 * X₁ * t ^ 2)
    (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    OverO (P + P) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * (X - X₁ * t ^ 2) ^ 2 - M * N := by
  have h4 := four_ne h2
  rcases h₁ with ⟨h0, h⟩ | ⟨hP, h0, hz, h⟩
  · by_cases hn : N₁ = 0
    · have hP : P + P = 0 := by
        by_contra hP; exact (h.n_ne_zero_iff h0).2 hP hn
      have ht0 : t = 0 := by rw [ht, hn, zero_mul]
      have hM0 : M ≠ 0 := by
        obtain ⟨x, y, hxy, rfl, rfl⟩ := h
        have := hxy.tangent_ne ((mul_eq_zero.1 hn).resolve_right (pow_ne_zero 3 h0))
        have e : M = 2 * (3 * x ^ 2 + a) * f ^ 4 * g := by rw [hM, ← hL]; ring
        rw [e]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 this) (pow_ne_zero 4 h0)) hg
      rw [ht0] at hX hN hf
      refine ⟨Or.inr ⟨hP, fun hx => hM0 ?_, by rw [hf, mul_zero], ?_⟩, ?_⟩
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination 4 * hx - hX)
      · rw [hN]; linear_combination -X ^ 2 * hX
      · rw [ht0, hN, hf]; linear_combination X * hX
    · have hf' : f' ≠ 0 := by rw [hf, ht]; exact mul_ne_zero h0 (mul_ne_zero hn hg)
      have := h.tangent h2 hL g t M hf' hf ht hM hX hN
      exact ⟨Or.inl ⟨hf', this.1⟩, this.2⟩
  · have eM : M = 6 * X₁ ^ 2 * g := by rw [hM, ← hL, hz]; ring
    have eX : X = X₁ ^ 4 * g ^ 2 := by
      apply mul_left_cancel₀ h4
      rw [hX, eM, ht]; linear_combination -8 * X₁ * g ^ 2 * h
    have eN : N = 2 * X₁ ^ 6 * g ^ 3 := by
      rw [hN, eX, eM, ht]
      linear_combination (6 * X₁ ^ 3 * g ^ 3 - (N₁ ^ 2 + 4 * X₁ ^ 3) * g ^ 3) * h
    have ef : f' = 0 := by rw [hf, hz, zero_mul]
    refine ⟨Or.inr ⟨by rw [hP, add_zero], eX ▸ mul_ne_zero (pow_ne_zero 4 h0) (pow_ne_zero 2 hg), ef, ?_⟩, ?_⟩
    · rw [eN, eX]; ring
    · rw [eN, eX, eM, ef, ht]
      linear_combination (-2 * X₁ ^ 2 * g ^ 4 * (N₁ ^ 2 - 4 * X₁ ^ 3) - 12 * X₁ ^ 5 * g ^ 4) * h

/-- A doubling keeps `(0, 0, 0)`. -/
theorem Lost.tangent (h2 : (2 : F) ≠ 0) (h₁ : Lost P f X₁ N₁)
    (hL : 2 * (3 * X₁ ^ 2 + a * f ^ 4) = L₂) (g t M : F) (_ : True) (hf : f' = f * t)
    (ht : t = N₁ * g) (hM : M = L₂ * g) (hX : 4 * X = M ^ 2 - 8 * X₁ * t ^ 2)
    (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    Lost (P + P) f' X N ∧ 2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * (X - X₁ * t ^ 2) ^ 2 - M * N := by
  obtain ⟨rfl, rfl, rfl⟩ := h₁
  have eM : M = 0 := by rw [hM, ← hL]; ring
  have eX : X = 0 := mul_left_cancel₀ (four_ne h2) (by rw [hX, eM]; ring)
  refine ⟨⟨by rw [hf]; ring, eX, by rw [hN, eM]; ring⟩, by rw [eX, eM, hf]; ring⟩

/-- STATUS: the chord rule on equal points gives `(0, 0, 0)`. -/
theorem Over.chord_same (h2 : (2 : F) ≠ 0) (h₁ : Over P f X₁ N₁) (h₂ : Over Q f X₂ N₂)
    (g t M : F) (e : P - Q = 0)
    (hf : f' = f * t) (ht : t = (X₁ - X₂) * g) (hM : M = (N₁ - N₂) * g)
    (hX : 4 * X = M ^ 2 - 4 * (X₁ + X₂) * t ^ 2) (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    Lost (P + Q) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * ((X - X₁ * t ^ 2) * (X - X₂ * t ^ 2)) - M * N := by
  obtain ⟨x, y, p, rfl, rfl⟩ := h₁
  obtain ⟨x', y', q, rfl, rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := p.same q e
  have et : t = 0 := by rw [ht]; ring
  have eM : M = 0 := by rw [hM]; ring
  have eX : X = 0 := mul_left_cancel₀ (four_ne h2) (by rw [hX, eM, et]; ring)
  exact ⟨⟨by rw [hf, et]; ring, eX, by rw [hN, eM, et]; ring⟩, by rw [hf, eX, eM, et]; ring⟩

/-- STATUS: the chord rule on opposite points that are not equal gives the point at infinity in the form
`(s^2, 2 s^3, 0)`, `s ≠ 0`. -/
theorem Over.chord_opposite (h2 : (2 : F) ≠ 0) (h₁ : Over P f X₁ N₁) (h₂ : Over Q f X₂ N₂)
    (g t M : F) (H : f ≠ 0 ∧ g ≠ 0 ∧ P + Q = 0 ∧ P - Q ≠ 0)
    (hf : f' = f * t) (ht : t = (X₁ - X₂) * g) (hM : M = (N₁ - N₂) * g)
    (hX : 4 * X = M ^ 2 - 4 * (X₁ + X₂) * t ^ 2) (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    OverO (P + Q) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * ((X - X₁ * t ^ 2) * (X - X₂ * t ^ 2)) - M * N := by
  obtain ⟨h0, hg, e, ne⟩ := H
  have eX : X₁ = X₂ := by
    by_contra h; exact ((h₁.sub_ne_zero_iff h0 h₂).1 (sub_ne_zero.2 h)).2 e
  have hM0 : M ≠ 0 := by
    rw [hM]
    refine mul_ne_zero (fun h => ne (sub_eq_zero.2 ?_)) hg
    rw [sub_eq_zero] at h
    subst eX h
    exact h₁.point_eq h2 h0 h₂
  have et : t = 0 := by rw [ht, eX]; ring
  rw [et] at hX hN hf ⊢
  refine ⟨Or.inr ⟨e, fun hx => hM0 ?_, by rw [hf, mul_zero], ?_⟩, ?_⟩
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination 4 * hx - hX)
  · rw [hN]; linear_combination -X ^ 2 * hX
  · rw [hN, hf]; linear_combination X * hX

/-- The chord rule on opposite points, equal or not. -/
theorem Over.chord_flat (_ : (2 : F) ≠ 0) (h₁ : Over P f X₁ N₁) (h₂ : Over Q f X₂ N₂)
    (g t M : F) (e : P + Q = 0)
    (hf : f' = f * t) (ht : t = (X₁ - X₂) * g) (_ : M = (N₁ - N₂) * g)
    (hX : 4 * X = M ^ 2 - 4 * (X₁ + X₂) * t ^ 2) (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    Flat (P + Q) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * ((X - X₁ * t ^ 2) * (X - X₂ * t ^ 2)) - M * N := by
  obtain ⟨x, y, p, rfl, rfl⟩ := h₁
  obtain ⟨x', y', q, rfl, rfl⟩ := h₂
  have ex : x = x' := (p.x_eq_iff q).2 (Or.inr (add_eq_zero_iff_eq_neg.1 e))
  have et : t = 0 := by rw [ht, ex]; ring
  rw [et] at hX hN hf ⊢
  exact ⟨⟨by rw [hf, mul_zero], by rw [hN]; linear_combination -X ^ 2 * hX⟩,
    by rw [hN, hf]; linear_combination X * hX⟩

/-- STATUS: the chord rule on the point at infinity (or `(0, 0, 0)`) and a point brought to its denominator
gives `(0, 0, 0)`. -/
theorem Flat.chord_left (h2 : (2 : F) ≠ 0) (h₁ : Flat P f X₁ N₁) (h₂ : Lost Q f X₂ N₂)
    (g t M : F) (_ : True)
    (hf : f' = f * t) (ht : t = (X₁ - X₂) * g) (hM : M = (N₁ - N₂) * g)
    (hX : 4 * X = M ^ 2 - 4 * (X₁ + X₂) * t ^ 2) (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    Lost (P + Q) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * ((X - X₁ * t ^ 2) * (X - X₂ * t ^ 2)) - M * N := by
  obtain ⟨rfl, h⟩ := h₁
  obtain ⟨-, rfl, rfl⟩ := h₂
  have eX : X = 0 := mul_left_cancel₀ (four_ne h2) (by rw [hX, hM, ht]; linear_combination g ^ 2 * h)
  have eN : N = 0 := by rw [hN, eX, hM, ht]; ring
  exact ⟨⟨by rw [hf]; ring, eX, eN⟩, by rw [hf, eX, eN]; ring⟩

/-- The same with the operands exchanged. -/
theorem Flat.chord_right (h2 : (2 : F) ≠ 0) (h₁ : Lost P f X₁ N₁) (h₂ : Flat Q f X₂ N₂)
    (g t M : F) (_ : True)
    (hf : f' = f * t) (ht : t = (X₁ - X₂) * g) (hM : M = (N₁ - N₂) * g)
    (hX : 4 * X = M ^ 2 - 4 * (X₁ + X₂) * t ^ 2) (hN : N = M * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) :
    Lost (P + Q) f' X N ∧
      2 * (3 * X ^ 2 + a * f' ^ 4) = 2 * ((X - X₁ * t ^ 2) * (X - X₂ * t ^ 2)) - M * N := by
  obtain ⟨rfl, h⟩ := h₂
  obtain ⟨-, rfl, rfl⟩ := h₁
  have eX : X = 0 := mul_left_cancel₀ (four_ne h2) (by rw [hX, hM, ht]; linear_combination g ^ 2 * h)
  have eN : N = 0 := by rw [hN, eX, hM, ht]; ring
  exact ⟨⟨by rw [hf]; ring, eX, eN⟩, by rw [hf, eX, eN]; ring⟩

/-- STATUS: `2 R + T` in one step gives `(0, 0, 0)` for `T = R`. -/
theorem Over.twice_same (_ : (2 : F) ≠ 0) (hR : Over P f X N) (hT : Over Q f X₁ N₁)
    (E g k : F) (e : Q - P = 0) (hf : f' = f * (E * g))
    (hE : E = (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X))
    (hk : k = (N₁ - N) * E + 4 * (X₁ - X) ^ 3 * N)
    (hX : X' = (X₁ * E ^ 2 + 4 * (X₁ - X) * N * k) * g ^ 2)
    (hN : N' = (2 * k * (2 * N * (k + 4 * (X₁ - X) ^ 3 * N) + E ^ 2) - N₁ * E ^ 3) * g ^ 3) :
    Lost (P + P + Q) f' X' N' := by
  obtain ⟨x, y, p, rfl, rfl⟩ := hR
  obtain ⟨x', y', q, rfl, rfl⟩ := hT
  obtain ⟨rfl, rfl⟩ := q.same p e
  have eE : E = 0 := by rw [hE]; ring
  have ek : k = 0 := by rw [hk]; ring
  exact ⟨by rw [hf, eE]; ring, by rw [hX, eE, ek]; ring, by rw [hN, eE, ek]; ring⟩

/-- STATUS: `2 R + T` in one step gives the point at infinity in the form `(s^2, 2 s^3, 0)`, `s ≠ 0`,
for `T = -2 R`, `T ≠ R`. -/
theorem Over.twice_infinity (h2 : (2 : F) ≠ 0) (hR : Over P f X N) (hT : Over Q f X₁ N₁)
    (E g k : F) (H : f ≠ 0 ∧ g ≠ 0 ∧ P + P + Q = 0 ∧ Q - P ≠ 0) (hf : f' = f * (E * g))
    (hE : E = (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X))
    (hk : k = (N₁ - N) * E + 4 * (X₁ - X) ^ 3 * N)
    (hX : X' = (X₁ * E ^ 2 + 4 * (X₁ - X) * N * k) * g ^ 2)
    (hN : N' = (2 * k * (2 * N * (k + 4 * (X₁ - X) ^ 3 * N) + E ^ 2) - N₁ * E ^ 3) * g ^ 3) :
    OverO (P + P + Q) f' X' N' := by
  obtain ⟨h0, hg, e, ne⟩ := H
  have eE : E = 0 := by
    by_contra h; exact ((Over.twice_add_ne_zero_iff h2 h0 hR hT).1 (hE ▸ h)).2 e
  have hn : N ≠ 0 := (hR.n_ne_zero_iff h0).2 fun h => hT.ne_zero (by rwa [h, zero_add] at e)
  have hh : X₁ - X ≠ 0 := (hT.sub_ne_zero_iff h0 hR).2 ⟨ne, fun h => hR.ne_zero (by
    rw [add_assoc, add_comm P Q, h, add_zero] at e; exact e)⟩
  have h4 := four_ne h2
  have ek : k = 4 * (X₁ - X) ^ 3 * N := by rw [hk, eE]; ring
  refine Or.inr ⟨e, ?_, by rw [hf, eE]; ring, by rw [hN, hX, eE, ek]; ring⟩
  rw [hX, eE, ek, show (X₁ * 0 ^ 2 + 4 * (X₁ - X) * N * (4 * (X₁ - X) ^ 3 * N)) * g ^ 2
    = (4 * (X₁ - X) ^ 2 * N * g) ^ 2 by ring]
  exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hh)) hn) hg)

/-- STATUS: `2 R + T` in one step gives `(0, 0, 0)` if `R` is the point at infinity (or `(0, 0, 0)`) and `T`, brought to
its denominator, is `(0, 0, 0)`. -/
theorem Flat.twice (_ : (2 : F) ≠ 0) (hR : Flat P f X N) (hT : Lost Q f X₁ N₁)
    (E g k : F) (_ : True) (hf : f' = f * (E * g))
    (hE : E = (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X))
    (hk : k = (N₁ - N) * E + 4 * (X₁ - X) ^ 3 * N)
    (hX : X' = (X₁ * E ^ 2 + 4 * (X₁ - X) * N * k) * g ^ 2)
    (hN : N' = (2 * k * (2 * N * (k + 4 * (X₁ - X) ^ 3 * N) + E ^ 2) - N₁ * E ^ 3) * g ^ 3) :
    Lost (P + P + Q) f' X' N' := by
  obtain ⟨rfl, h⟩ := hR
  obtain ⟨-, rfl, rfl⟩ := hT
  have ek : k = 0 := by rw [hk, hE]; linear_combination -N * h
  exact ⟨by rw [hf]; ring, by rw [hX, ek]; ring, by rw [hN, ek]; ring⟩

end NistP
