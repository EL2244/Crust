import Refine.Frazil.Proof.Keygen.Base
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.ReduceModChar
import MoulinTables.Proof.KeyValues
/-! # Roots, digits and comparisons on values -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Classical
open Refine.SeedEngine.Large (P Fp)
open _root_.MoulinTables (cubeRoot tritOf testBit)

theorem fermat {a : Fp} (h : a ≠ 0) : a ^ 506115506930880 = 1 := by
  have := ZMod.pow_card_sub_one_eq_one h
  rwa [show P - 1 = 506115506930880 by rw [P_eq]] at this
theorem two_ne : (2 : Fp) ≠ 0 := by decide +kernel

/-! ## Square roots -/
/-- The element 31^((P - 1) / 64). -/
def g : Fp := 31 ^ 7908054795795
theorem g_power : (31 : ZMod 506115506930881) ^ 253057753465440 = -1 := by reduce_mod_char
theorem g_32 : g ^ 32 = -1 := by rw [g, ← pow_mul]; exact g_power
theorem g_64 : g ^ 64 = 1 := by rw [show 64 = 32 * 2 from rfl, pow_mul, g_32]; ring
theorem g_primitive : IsPrimitiveRoot (g ^ 2) 32 := by
  have h : orderOf (g ^ 2) = 2 ^ (4 + 1) := orderOf_eq_prime_pow (p := 2)
    (by rw [← pow_mul, show 2 * 2 ^ 4 = 32 from rfl, g_32]; decide +kernel) (by rw [← pow_mul]; exact g_64)
  exact (show 32 = orderOf (g ^ 2) from h.symm) ▸ IsPrimitiveRoot.orderOf _
theorem low_or_neg {r : Fp} (h : r ≠ 0) : r.val ≤ (P - 1) / 2 ↔ ¬ (-r).val ≤ (P - 1) / 2 := by
  have := ZMod.neg_val r
  have h1 := ZMod.val_lt r
  have h2 : r.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  rw [if_neg h] at this
  have := P_eq
  omega
theorem root_eq {r : Fp} (h : r ≠ 0) (hr : r.val ≤ (P - 1) / 2) : root (r ^ 2) = r := by
  have := epsilon_spec (p := fun s : Fp => s.val ≤ (P - 1) / 2 ∧ s ^ 2 = r ^ 2) ⟨r, hr, rfl⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this.2 with e | e
  · exact e
  · exact absurd (e ▸ this.1) ((low_or_neg h).1 hr)
theorem square_sq {a : Fp} (h : a ≠ 0) : Square (a ^ 2) := ⟨pow_ne_zero _ h, a, sq a⟩
/-- An inverse of a root, with the sign that the root in the lower half asks. -/
theorem overRoot_eq {y v : Fp} (h : y * v ^ 2 = 1) : overRoot y = if (P - 1) / 2 < (y * v).val then -v else v := by
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have e : y = (y * v) ^ 2 := by linear_combination (-y) * h
  have hs : Square y := e ▸ square_sq (mul_ne_zero hy hv)
  rw [overRoot, if_pos hs]
  split
  · rename_i hl
    have hl' : (-(y * v)).val ≤ (P - 1) / 2 := by
      by_contra c
      exact absurd ((low_or_neg (mul_ne_zero hy hv)).2 c) (by omega)
    have : root y = -(y * v) := by
      have := root_eq (neg_ne_zero.2 (mul_ne_zero hy hv)) hl'
      rwa [neg_sq, ← e] at this
    rw [this]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h)
  · have : root y = y * v := by
      have := root_eq (mul_ne_zero hy hv) (by omega)
      rwa [← e] at this
    rw [this]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h)
theorem odd_power (y : Fp) : y * (y ^ 3954027397897 * y ^ 3954027397897) = y ^ 7908054795795 := by ring
theorem square_has_half {y : Fp} (h : Square y) : ∃ e < 32, g ^ (2 * e) = y ^ 7908054795795 := by
  obtain ⟨h0, a, rfl⟩ := h
  have ha : a ≠ 0 := by rintro rfl; simp at h0
  have : ((a * a) ^ 7908054795795) ^ 32 = 1 := by rw [← fermat ha]; ring
  obtain ⟨e, he, e'⟩ := g_primitive.eq_pow_of_pow_eq_one this
  exact ⟨e, he, by rw [pow_mul, e']⟩
theorem half_inverts {y : Fp} {e : ℕ} (he : e < 32) (h : g ^ (2 * e) = y ^ 7908054795795) :
    y * (y ^ 3954027397897 * g ^ ((64 - e) % 64)) ^ 2 = 1 := by
  have : g ^ (2 * e) * (g ^ ((64 - e) % 64)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_add]
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · simp
    · rw [show 2 * e + (64 - e) % 64 * 2 = 64 * 2 by omega, pow_mul, g_64, one_pow]
  rw [h, ← odd_power] at this
  linear_combination this
theorem overRoot_ne {y : Fp} : overRoot y ≠ 0 ↔ Square y := by
  unfold overRoot
  split
  · rename_i h
    refine iff_of_true (inv_ne_zero ?_) h
    obtain ⟨h0, a, rfl⟩ := h
    have ha : a ≠ 0 := by rintro rfl; simp at h0
    by_cases hl : a.val ≤ (P - 1) / 2
    · rwa [← sq, root_eq ha hl]
    · rw [← sq, ← neg_sq, root_eq (neg_ne_zero.2 ha) (by by_contra c; exact hl ((low_or_neg ha).2 c))]
      exact neg_ne_zero.2 ha
  · rename_i h
    exact iff_of_false (by simp) h

/-! ## Cube roots -/
theorem cube_inverse {y : Fp} (h : y ≠ 0) : y ^ 393645394279573 = (cubeRoot y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [cubeRoot, ← fermat h, ← pow_add])
theorem cube_test (y : Fp) : let t := y ^ 393645394279573; t * t * (t * y) = 1 ↔ Cube y := by
  intro t
  constructor
  · intro h
    have hy : y ≠ 0 := by rintro rfl; simp at h
    have ht : t ≠ 0 := pow_ne_zero _ hy
    exact ⟨hy, t⁻¹, by field_simp; linear_combination -h⟩
  · rintro ⟨h0, c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; simp at h0
    have : t * t * (t * c ^ 3) = (c ^ 506115506930880) ^ 7 := by simp only [t]; ring
    rw [this, fermat hc, one_pow]
theorem overCube_eq (y : Fp) : overCube y = if Cube y then y ^ 393645394279573 else 0 := by
  unfold overCube
  split
  · rename_i h; rw [cube_inverse h.1]
  · rfl
theorem overCube_ne {y : Fp} : overCube y ≠ 0 ↔ Cube y := by
  rw [overCube_eq]
  split
  · rename_i h; exact iff_of_true (pow_ne_zero _ h.1) h
  · rename_i h; exact iff_of_false (by simp) h

theorem digits_holds : Digits := by
  intro a ha
  have hc : Cube (a ^ 3) := ⟨pow_ne_zero _ ha, a, rfl⟩
  refine ⟨square_sq ha, hc, ?_, ?_, ?_⟩
  · rw [bitPoint, overRoot, if_pos (square_sq ha)]
    split
    · rename_i hl
      rw [root_eq ha hl, mul_inv_cancel₀ ha, one_add_one_eq_two, mul_inv_cancel₀ two_ne]
    · rename_i hl
      rw [← neg_sq, root_eq (neg_ne_zero.2 ha) (by by_contra c; exact hl ((low_or_neg ha).2 c)), inv_neg, mul_neg, mul_inv_cancel₀ ha]
      simp
  · rw [tritPoint, overCube, if_pos hc]
    rfl
  · rw [tritPoint, overCube, if_pos hc]
    have back : cubeRoot (a ^ 3) ^ 3 = a ^ 3 := MoulinTables.KeyValues.cube_back ha
    generalize cubeRoot (a ^ 3) = c at back
    have h0 : c ≠ 0 := fun e => hc.1 (by rw [← back, e, zero_pow three_ne_zero])
    obtain ⟨d, hd⟩ := MoulinTables.KeyValues.rootAt_onto (w := a * c⁻¹) (by rw [mul_pow, inv_pow, back, mul_inv_cancel₀ hc.1])
    have e : a * c⁻¹ - a ^ 2 * c⁻¹ ^ 2 = (MoulinCores.trit d : Fp) * 142677775827555 := by
      rw [← mul_pow, ← hd]; exact MoulinTables.KeyValues.rootAt_trit d
    rw [e, mul_inv_cancel_right₀ MoulinTables.KeyValues.divisor_ne']
    fin_cases d <;> simp [MoulinCores.trit]

end Refine.Frazil.Keygen.Proof
