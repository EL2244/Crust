import Graupel.Proof.NoiseSlotRing
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Polynomial Graupel.Proof.Rows

theorem cells : Cells := by unfold Cells; decide +kernel
theorem sized : ∀ φ : ZP, φ.valMinAbs.natAbs ≤ 384 ∧ (φ.valMinAbs.natAbs : ZP) ^ 2 = φ ^ 2 ∧
    (φ ≠ 0 → φ.valMinAbs.natAbs ≠ 0 ∧ φ * (φ.valMinAbs.natAbs : ZP)⁻¹ = φ.valMinAbs.sign) := by decide +kernel
theorem squares_differ : Set.InjOn (fun a : ℕ => (a : ZP) ^ 2) (range 385 : Finset ℕ) := fun a ha b hb h => by
  have ha := mem_range.1 ha
  have hb := mem_range.1 hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · have : a % 769 = b % 769 := (ZMod.natCast_eq_natCast_iff' ..).1 h
    omega
  · have : 769 ∣ a + b := (ZMod.natCast_eq_zero_iff ..).1 (by rw [Nat.cast_add, h, neg_add_cancel])
    omega
theorem looks : Looks := by
  have inj : Set.InjOn (fun a : ℕ => (a : ZP) ^ 2) (Icc 1 384 : Finset ℕ) :=
    squares_differ.mono fun a ha => by simp at ha ⊢; omega
  refine ⟨fun t => ⟨(Lagrange.degree_interpolate_lt _ inj).trans_eq (by rw [Nat.card_Icc]; rfl), fun φ => ?_⟩,
    (Lagrange.degree_interpolate_lt _ squares_differ).trans_eq (by rw [card_range]; rfl), fun φ => ?_⟩
  · obtain rfl | ne := eq_or_ne φ 0
    · simp [signed]
    obtain ⟨top, sq, rest⟩ := sized φ
    obtain ⟨pos, sign⟩ := rest ne
    rw [← sq, cellPoly, Lagrange.eval_interpolate_at_node _ inj (mem_Icc.2 ⟨by omega, top⟩), mul_left_comm, sign, signed]
    push_cast; ring
  · obtain ⟨top, sq, -⟩ := sized φ
    rw [← sq, signPoly, Lagrange.eval_interpolate_at_node _ squares_differ (mem_range.2 (by omega)), quarter, Int.toNat_natCast]

theorem signs : Signs := fun x e hx ⟨d, h⟩ => by
  obtain rfl : e = x + 769 * d := by rw [← h]; ring
  have z : (769 * d) ^ 4 = 0 := by rw [mul_pow, four_zero, zero_mul]
  generalize 769 * d = y at z
  rcases hx with rfl | rfl <;> push_cast
  · linear_combination (-70 - 84 * y - 35 * y ^ 2 - 5 * y ^ 3) * z
  · linear_combination (70 - 84 * y + 35 * y ^ 2 - 5 * y ^ 3) * z
end Graupel.Proof.Noise.Slots
