import Graupel.Adaptive.Proof.CentreFeeds
import Graupel.Adaptive.Whole.Statement.Signer
/-! # Graupel under adaptive corruption: the centre that the ideal signer gives at a place of the lock -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open scoped ENNReal

/-- The signer's answer to a lock under the mask M, for the real errors w. -/
def answer (C : Sign.Caps) (M : LockPlace → ℝ) (w : LockPlace → Fin (2 ^ C.bits) × ℤ) (S H : Finset Party) (sd : Party → Key) :
    Signer.Centres C := (fun π => Centre.fine (2 ^ C.bits) (M π + (gridPoint (w π).1 + (w π).2) / P) : Signer.Centres C) + Signer.encoded C S H sd
/-- Its centre differs from the simulator's by the encoding and a multiple of 2^11. -/
theorem centre_eq (C : Sign.Caps) (bits : 11 ≤ C.bits) (M w S H sd π) (o : ℝ) : ∃ j : ℤ, Centre.centre _ (answer C M w S H sd π) o =
    2 ^ 11 * ⌊((2 ^ C.bits : ℕ) : ℝ) * P * M π⌋ / ((2 ^ C.bits : ℕ) * P) + o + 2 ^ 11 * ((gridPoint (w π).1 + (w π).2) / 769) +
      ((∑ i ∈ H, encodeString S i (sd i) π : ℕ) + 2 ^ 11 * j : ℤ) := by
  rw [answer, Pi.add_apply, Signer.encoded, Centre.fine_add, ← Int.cast_natCast (R := Centre.Fine _), ← Int.cast_add,
    Centre.centre_cast, wrap]
  generalize ∑ i ∈ H, encodeString S i (sd i) π = c
  generalize ⌊(_ : ℝ) / ((2 ^ 11 : ℕ) : ℝ)⌋ = j
  refine ⟨-j, ?_⟩
  have : (((2 ^ C.bits : ℕ) : ℝ)) = 2 ^ 11 * 2 ^ (C.bits - 11) := by rw [← pow_add, Nat.add_sub_cancel' bits]; norm_num
  simp only [gridPoint, P, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, this]
  push_cast
  field_simp; ring
theorem mean_answer (C : Sign.Caps) (E : Sign.Engine) (l' M S H sd) (F : Signer.Centres C → ℝ≥0∞) :
    mean (Centre.masked (Sign.setup C E) (Signer.whole l') M) (fun Y => F (Y + Signer.encoded C S H sd)) =
      mean (each (64 * 256) fun _ => realError (2 ^ C.bits)) fun w => F (answer C M w S H sd) := by
  have e : Centre.masked (Sign.setup C E) (Signer.whole l') M = (each (64 * 256) fun _ => realError (2 ^ C.bits)).map fun w π =>
    Centre.fine (2 ^ C.bits) (M π + (gridPoint (w π).1 + (w π).2) / P) := Lock.each_pmf_map ..
  rw [e, mean_map]
  simp only [answer]
end Graupel.Falls.Sums
