import Moulin.Proof.Signer.Whole.Gadget
open Moulin.Proof.Nonce
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games
open scoped ENNReal

theorem th_lt : ∀ k, th k < 4 ^ 23 := by decide
theorem noise_weights (L : Fin 12 → Fin 13 → Fp) : ∑ k : Fin 13, (2 : Fp) ^ (31 + min k.val 11) • L (.ofNat 12 (min k.val 11)) k =
    ∑ i : Fin 11, 2 ^ (31 + i.val) * L i.castSucc (i.castLE (by decide)) + 2 ^ 42 * (L 11 11 + L 11 12) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc, mul_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
  have := i.2
  rw [show min i.castSucc.castSucc.val 11 = i.val from min_eq_left (by simp only [Fin.val_castSucc]; omega),
    show Fin.ofNat 12 i.val = i.castSucc from Fin.ext (Nat.mod_eq_of_lt (by omega))]
  rfl

theorem coordinate (ω : Om) : (2 : Fp)⁻¹ • ∑ i, (Nonce.M i : Fp) • (sign (ω.1 i) : Fp) +
    ((2 : Fp)⁻¹ • ∑ i, (V i : Fp) • (sign (ω.1 i) : Fp)) * ∑ i, ((ω.2 i).toNat : Fp) = tv ω := by
  have half (v : Fin 14 → ℤ) (z : ℤ) (h : 2 * z = dot v ω.1) :
      (2 : Fp)⁻¹ • ∑ i, (v i : Fp) • (sign (ω.1 i) : Fp) = z := by
    have := congrArg (Int.cast : ℤ → Fp) h
    simp only [dot, Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at this
    exact (congrArg ((2 : Fp)⁻¹ * ·) this.symm).trans (inv_mul_cancel_left₀ two_ne _)
  have bit (b : Bool) : (b.toNat : Fp) = bt b := by cases b <;> simp [bt]
  simp only [half _ _ (two_la ω), half _ _ (two_lb ω), bit, tv, lc, Int.cast_add, Int.cast_mul,
    Int.cast_sum]

end Moulin.Proof.Up
