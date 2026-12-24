import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Square roots that carry an inversion

In a finite field with `q ≡ 3 (mod 4)` elements, one exponentiation gives a square root and an
inverse at the same time: for `r = (f t^2)^((q-3)/4)` and `y = f t r`, the test `y^2 = f`
tells whether `f` is a square, and then `r y = 1/t` and `r t = 1/y`.
This is the simultaneous inversion and square root of Hamburg, "Fast and compact elliptic-curve
cryptography" (ePrint 2012/309, section 2.3). All inputs are public where this is used.
-/
namespace NistP.PublicInput

section AnyField
variable {F : Type*} [Field F]

/-- STATUS: If `y = f t r` passes the test `y^2 = f` and `f ≠ 0`, then `r y t = 1`, however
`r` was found: so `r y` is the inverse of `t` and `r t` the inverse of `y`. -/
theorem inv_of_root_test {f t r y : F} (hy : y = f * t * r) (hf : f ≠ 0) (h : y ^ 2 = f) :
    r * y * t = 1 := by
  apply mul_left_cancel₀ hf
  subst hy
  linear_combination h

theorem ne_zero_of_root_test {f t r y : F} (hy : y = f * t * r) (hf : f ≠ 0) (h : y ^ 2 = f) :
    t ≠ 0 := by
  rintro rfl
  simpa using inv_of_root_test hy hf h

end AnyField

variable {F : Type*} [Field F] [Fintype F]

theorem ringChar_ne_two (hq : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h
  have := FiniteField.even_card_of_char_two h
  omega

theorem two_ne_zero_of_card (hq : Fintype.card F % 4 = 3) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two hq)

/-- Euler's criterion for a square. -/
theorem pow_half_of_isSquare (hq : Fintype.card F % 4 = 3) {v : F} (hv : v ≠ 0)
    (h : IsSquare v) : v ^ (Fintype.card F / 2) = 1 :=
  (FiniteField.isSquare_iff (ringChar_ne_two hq) hv).1 h

/-- Euler's criterion for a non-square. -/
theorem pow_half_of_not_isSquare (hq : Fintype.card F % 4 = 3) {v : F}
    (h : ¬ IsSquare v) : v ^ (Fintype.card F / 2) = -1 := by
  have hv : v ≠ 0 := by rintro rfl; exact h IsSquare.zero
  rcases FiniteField.pow_dichotomy (ringChar_ne_two hq) hv with h1 | h1
  · exact absurd ((FiniteField.isSquare_iff (ringChar_ne_two hq) hv).2 h1) h
  · exact h1

omit [Fintype F] in
theorem isSquare_mul_sq_iff {f t : F} (ht : t ≠ 0) : IsSquare (f * t ^ 2) ↔ IsSquare f := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s / t, ?_⟩
    field_simp
    linear_combination hs
  · rintro ⟨s, rfl⟩
    exact ⟨s * t, by ring⟩

/-- `-1` is no square, so of `f` and `-f` exactly one is a square. -/
theorem isSquare_neg_iff (hq : Fintype.card F % 4 = 3) {f : F} (hf : f ≠ 0) :
    IsSquare (-f) ↔ ¬ IsSquare f := by
  have h2 := two_ne_zero_of_card hq
  have hodd : Odd (Fintype.card F / 2) := by rw [Nat.odd_iff]; omega
  rw [FiniteField.isSquare_iff (ringChar_ne_two hq) (neg_ne_zero.2 hf), hodd.neg_pow]
  constructor
  · intro h hs
    rw [pow_half_of_isSquare hq hf hs] at h
    exact h2 (by linear_combination -h)
  · intro h
    rw [pow_half_of_not_isSquare hq h, neg_neg]

/-- The power that is taken: `v^((q-3)/4)`. -/
def invRootPow (v : F) : F := v ^ ((Fintype.card F - 3) / 4)

/-- The candidate for a square root: `v^((q+1)/4)`. -/
def rootPow (v : F) : F := v ^ ((Fintype.card F + 1) / 4)

theorem invRootPow_sq_mul (hq : Fintype.card F % 4 = 3) (v : F) :
    invRootPow v ^ 2 * v = v ^ (Fintype.card F / 2) := by
  unfold invRootPow
  rw [← pow_mul, ← pow_succ]
  congr 1
  omega

theorem rootPow_sq (hq : Fintype.card F % 4 = 3) (v : F) :
    rootPow v ^ 2 = v * v ^ (Fintype.card F / 2) := by
  unfold rootPow
  rw [← pow_mul, ← pow_succ']
  congr 1
  omega

theorem rootPow_eq (hq : Fintype.card F % 4 = 3) (v : F) : rootPow v = v * invRootPow v := by
  unfold rootPow invRootPow
  rw [← pow_succ']
  congr 1
  omega

/-- STATUS: For `q ≡ 3 (mod 4)`, `y = f^((q+1)/4)` has `y^2 = f` exactly if `f` is a square. -/
theorem rootPow_sq_eq_iff (hq : Fintype.card F % 4 = 3) (f : F) :
    rootPow f ^ 2 = f ↔ IsSquare f := by
  constructor
  · intro h
    exact ⟨rootPow f, by rw [← sq, h]⟩
  · intro h
    rw [rootPow_sq hq]
    by_cases hf : f = 0
    · simp [hf]
    · rw [pow_half_of_isSquare hq hf h, mul_one]

/-- For a non-square `f`, `y = f^((q+1)/4)` has `y^2 = -f`. -/
theorem rootPow_sq_of_not_isSquare (hq : Fintype.card F % 4 = 3) {f : F} (h : ¬ IsSquare f) :
    rootPow f ^ 2 = -f := by
  rw [rootPow_sq hq, pow_half_of_not_isSquare hq h]; ring

theorem root_with_inverse_sq (hq : Fintype.card F % 4 = 3) (f t : F) :
    (f * t * invRootPow (f * t ^ 2)) ^ 2 = f * (f * t ^ 2) ^ (Fintype.card F / 2) := by
  rw [← invRootPow_sq_mul hq]; ring

/-- STATUS: Root and inverse from one power. For `q ≡ 3 (mod 4)`, `f ≠ 0`, any `t`,
`r = (f t^2)^((q-3)/4)` and `y = f t r`: the test `y^2 = f` passes exactly if `f` is a square
and `t ≠ 0`. (Then `r y t = 1` by `inv_of_root_test`.) -/
theorem root_with_inverse_iff (hq : Fintype.card F % 4 = 3) {f t : F} (hf : f ≠ 0) :
    (f * t * invRootPow (f * t ^ 2)) ^ 2 = f ↔ IsSquare f ∧ t ≠ 0 := by
  constructor
  · intro h
    exact ⟨⟨_, by rw [← sq, h]⟩, ne_zero_of_root_test rfl hf h⟩
  · rintro ⟨h, ht⟩
    rw [root_with_inverse_sq hq,
      pow_half_of_isSquare hq (mul_ne_zero hf (pow_ne_zero 2 ht)) ((isSquare_mul_sq_iff ht).2 h),
      mul_one]

/-- STATUS: The same power for a non-square `f` and `t ≠ 0` gives `y^2 = -f`; for `t = 0`
it gives `y = 0`. -/
theorem root_with_inverse_cases (hq : Fintype.card F % 4 = 3) (f t : F) :
    (¬ IsSquare f → t ≠ 0 → (f * t * invRootPow (f * t ^ 2)) ^ 2 = -f) ∧
      (t = 0 → f * t * invRootPow (f * t ^ 2) = 0) := by
  refine ⟨fun h ht => ?_, fun h => by simp [h]⟩
  rw [root_with_inverse_sq hq,
    pow_half_of_not_isSquare hq (fun h' => h ((isSquare_mul_sq_iff ht).1 h'))]
  ring

/-- STATUS: For `q ≡ 3 (mod 4)`, any `y` with `y^2 = -f`, `f ≠ 0`, shows that `f` is no square. -/
theorem not_isSquare_of_sq_eq_neg (hq : Fintype.card F % 4 = 3) {f y : F} (hf : f ≠ 0)
    (h : y ^ 2 = -f) : ¬ IsSquare f :=
  (isSquare_neg_iff hq hf).1 ⟨y, by rw [← sq, h]⟩

/-- STATUS: For `f ≠ 0`, a root `ρ` of `f g` and a root `y` of `f` give the root `ρ / y` of `g`; but
`f g` is a square also where neither `f` nor `g` is, so a test on the product alone decides neither. -/
theorem root_of_product (hq : Fintype.card F % 4 = 3) {f g : F} (hf : f ≠ 0) :
    (∀ ρ y : F, ρ ^ 2 = f * g → y ^ 2 = f → (ρ / y) ^ 2 = g) ∧
      (¬ IsSquare f → ¬ IsSquare g → IsSquare (f * g)) := by
  refine ⟨fun ρ y h hy => ?_, fun h h' => ?_⟩
  · rw [div_pow, h, hy]; field_simp
  · have hg : g ≠ 0 := by rintro rfl; exact h' IsSquare.zero
    obtain ⟨s, hs⟩ := (isSquare_neg_iff hq hf).2 h
    obtain ⟨u, hu⟩ := (isSquare_neg_iff hq hg).2 h'
    exact ⟨s * u, by linear_combination (-g) * hs + (s * s) * hu⟩

/-! ## The prime field -/

section Prime
variable {p : ℕ} [Fact p.Prime]

theorem invRootPow_zmod (v : ZMod p) : invRootPow v = v ^ ((p - 3) / 4) := by
  simp [invRootPow, ZMod.card]

theorem rootPow_zmod (v : ZMod p) : rootPow v = v ^ ((p + 1) / 4) := by
  simp [rootPow, ZMod.card]

theorem card_mod_four (hp : p % 4 = 3) : Fintype.card (ZMod p) % 4 = 3 := by
  rwa [ZMod.card]

/-- The parity of the canonical representative changes with the sign. -/
theorem val_neg_mod_two (hp : p % 4 = 3) {y : ZMod p} (hy : y ≠ 0) :
    (-y).val % 2 = 1 - y.val % 2 := by
  rw [ZMod.neg_val, ite_eq_right hy]
  have := ZMod.val_lt y
  omega

/-- STATUS: A square root is fixed by its parity: `y^2 = w^2` and equal parities of the canonical
representatives give `y = w`. -/
theorem eq_of_sq_eq_of_parity (hp : p % 4 = 3) {y w : ZMod p} (h : y ^ 2 = w ^ 2)
    (hpar : y.val % 2 = w.val % 2) : y = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
  · exact h1
  · by_cases hw : w = 0
    · simpa [hw] using h1
    · rw [h1, val_neg_mod_two hp hw] at hpar
      omega

end Prime

/-! Sanity: `p = 11`, `f = 3 = 5^2`, `t = 2`; and the non-square `f = 2`. -/
example : ((3 : ZMod 11) * 2 * (3 * 2 ^ 2) ^ ((11 - 3) / 4)) ^ 2 = 3 := by decide
example : ((2 : ZMod 11) * 2 * (2 * 2 ^ 2) ^ ((11 - 3) / 4)) ^ 2 = -2 := by decide

end NistP.PublicInput
