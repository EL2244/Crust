import NistP.Spec.Short
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Counting points

Only elementary counting is used, not Hasse's bound: a curve over a field with `q` elements has at
most `2 q + 1` points, and a curve and its quadratic twist have `2 q + 2` points together.
-/
namespace NistP
open WeierstrassCurve Finset

variable {F : Type*} [Field F] {a b : F}

theorem short_Δ (a b : F) : (short a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [short, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring

/-- On a curve with nonzero discriminant every solution of the equation is a point. -/
theorem exists_isAff_of_disc (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {x y : F}
    (h : y ^ 2 = x ^ 3 + a * x + b) : ∃ P : Pt a b, IsAff P x y := by
  have hΔ : (short a b).Δ ≠ 0 := by
    rw [short_Δ, show (-16 : F) = -2 ^ 4 by norm_num]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ h2)) hd
  exact ⟨_, (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 ((short_equation_iff x y).2 h), rfl⟩

/-- A solution of the equation with `2 y ≠ 0` is a point, whatever the discriminant. -/
theorem nonsingular_of_two_mul_ne_zero {x y : F} (h : y ^ 2 = x ^ 3 + a * x + b)
    (hy : 2 * y ≠ 0) : (short a b).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(short_equation_iff x y).2 h, .inr fun e => hy ?_⟩
  simp [short] at e
  linear_combination e

/-- Coordinates of a point. -/
def coords : Pt a b → Option (Σ x : F, {y : F // y ^ 2 = x ^ 3 + a * x + b})
  | .zero => none
  | .some x y h => some ⟨x, y, (short_equation_iff x y).1 h.1⟩

theorem coords_injective : Function.Injective (coords (a := a) (b := b)) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e <;> simp only [coords, reduceCtorEq] at e
  · rfl
  · obtain ⟨rfl, e⟩ := Sigma.mk.inj (Option.some.inj e)
    obtain rfl : y = y' := congrArg Subtype.val (eq_of_heq e)
    rfl

theorem coords_bijective (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Function.Bijective (coords (a := a) (b := b)) := by
  refine ⟨coords_injective, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨P, h', -⟩ := exists_isAff_of_disc h2 hd h
    exact ⟨.some x y h', rfl⟩

variable [Fintype F] [DecidableEq F]

instance : Finite (Pt a b) := Finite.of_injective _ coords_injective

omit [Fintype F] [DecidableEq F] in
theorem card_sqrts_le (c : F) : Nat.card {y : F // y ^ 2 = c} ≤ 2 := by
  classical
  by_cases h : ∃ y : F, y ^ 2 = c
  · obtain ⟨y, rfl⟩ := h
    have : {z : F | z ^ 2 = y ^ 2} = (({y, -y} : Finset F) : Set F) := by
      ext z; simp [sq_eq_sq_iff_eq_or_eq_neg]
    change Nat.card {z : F | z ^ 2 = y ^ 2} ≤ 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact Finset.card_le_two
  · have : IsEmpty {y : F // y ^ 2 = c} := ⟨fun y => h ⟨y.1, y.2⟩⟩
    simp

omit [DecidableEq F] in
/-- STATUS: A curve over a field with `q` elements has at most `2 q + 1` points. -/
theorem card_le : Nat.card (Pt a b) ≤ 2 * Fintype.card F + 1 := by
  refine (Nat.card_le_card_of_injective _ coords_injective).trans ?_
  rw [Finite.card_option, Nat.card_sigma]
  have := Finset.sum_le_card_nsmul univ
    (fun x : F => Nat.card {y : F // y ^ 2 = x ^ 3 + a * x + b}) 2 fun x _ => card_sqrts_le _
  rw [Finset.card_univ, smul_eq_mul] at this
  omega

theorem card_eq_sum (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (Nat.card (Pt a b) : ℤ)
      = Fintype.card F + 1 + ∑ x : F, quadraticChar F (x ^ 3 + a * x + b) := by
  have hc : ringChar F ≠ 2 := fun e => h2 (by
    have := ringChar.Nat.cast_ringChar (R := F); rw [e] at this; exact_mod_cast this)
  rw [Nat.card_eq_of_bijective _ (coords_bijective h2 hd), Finite.card_option, Nat.card_sigma]
  have (x : F) : (Nat.card {y : F // y ^ 2 = x ^ 3 + a * x + b} : ℤ)
      = quadraticChar F (x ^ 3 + a * x + b) + 1 := by
    rw [← quadraticChar_card_sqrts hc, Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
  push_cast
  simp only [this, Finset.sum_add_distrib]
  simp; ring

/-- STATUS: If `d` is not a square, then `y^2 = x^3 + a x + b` and its twist
`y^2 = x^3 + a d^2 x + b d^3` have `2 q + 2` points together. -/
theorem card_add_card_twist (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {d : F}
    (hs : ¬IsSquare d) :
    Nat.card (Pt a b) + Nat.card (Pt (a * d ^ 2) (b * d ^ 3)) = 2 * Fintype.card F + 2 := by
  have hd0 : d ≠ 0 := fun e => hs (e ▸ IsSquare.zero)
  have hd' : 4 * (a * d ^ 2) ^ 3 + 27 * (b * d ^ 3) ^ 2 ≠ 0 := by
    rw [show 4 * (a * d ^ 2) ^ 3 + 27 * (b * d ^ 3) ^ 2 = (4 * a ^ 3 + 27 * b ^ 2) * d ^ 6 by ring]
    exact mul_ne_zero hd (pow_ne_zero _ hd0)
  have hχ : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hs
  have key : ∑ x : F, quadraticChar F (x ^ 3 + a * d ^ 2 * x + b * d ^ 3)
      = -∑ x : F, quadraticChar F (x ^ 3 + a * x + b) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd0), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.mulLeft₀_apply, show (d * x) ^ 3 + a * d ^ 2 * (d * x) + b * d ^ 3
      = d ^ 3 * (x ^ 3 + a * x + b) by ring, map_mul, map_pow, hχ]
    ring
  zify
  rw [card_eq_sum h2 hd, card_eq_sum h2 hd', key]; ring

/-- For `p ≡ 3 (mod 4)` the twist by `-1` changes the sign of `b`. -/
theorem card_add_card_neg {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {a b : ZMod p}
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Nat.card (Pt a b) + Nat.card (Pt a (-b)) = 2 * p + 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := fun e => by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e)
    have := Nat.le_of_dvd two_pos this
    omega
  have hs : ¬IsSquare (-1 : ZMod p) := fun h => ZMod.exists_sq_eq_neg_one_iff.1 h hp
  have := card_add_card_twist h2 hd hs
  rwa [show a * (-1) ^ 2 = a by ring, show b * (-1) ^ 3 = -b by ring, ZMod.card] at this

omit [Fintype F] in
/-- A finite point killed by a prime `q` has order `q`, which divides the number of points. -/
theorem prime_dvd_card {q : ℕ} (hq : q.Prime) {P : Pt a b} (h0 : P ≠ 0) (h : q • P = 0) :
    q ∣ Nat.card (Pt a b) := by
  have := Fact.mk hq
  exact addOrderOf_eq_prime h h0 ▸ addOrderOf_dvd_natCard P

/-- The number of points from a point of prime order `n` and one point of the twist: the count
is a multiple of `n` below `3 n`, and `2 n` would leave the twist `2 p + 2 - 2 n` points. -/
theorem card_eq_of_twist {p n : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {a b : ZMod p}
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hn : n.Prime) (h3 : 2 * p + 1 < 3 * n)
    {G : Pt a b} (hG : G ≠ 0) (hnG : n • G = 0)
    {T : Pt a (-b)} (hT : (2 * p + 2 - 2 * n) • T ≠ 0) : Nat.card (Pt a b) = n := by
  obtain ⟨c, hc⟩ := prime_dvd_card hn hG hnG
  have hle := card_le (a := a) (b := b)
  have hpos : 0 < Nat.card (Pt a b) := Nat.card_pos
  have hs := card_add_card_neg hp hd
  rw [ZMod.card] at hle
  have hc3 : c < 3 := by
    by_contra h
    have : n * 3 ≤ n * c := Nat.mul_le_mul_left n (by omega)
    omega
  interval_cases c
  · omega
  · omega
  · refine absurd ?_ hT
    rw [show 2 * p + 2 - 2 * n = Nat.card (Pt a (-b)) by omega]
    exact card_nsmul_eq_zero'

end NistP
