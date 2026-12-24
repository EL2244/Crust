import Graupel.Proof.BindWitBase
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range
open scoped ENNReal

def five : ℕ := Q / primes 0
theorem five_first_ne : (five : RQ) * first ≠ 0 := fun h => by
  have := coefs_mul five first 0
  rw [h, coefs_zero, coefs_first, if_pos rfl, mul_one] at this
  exact absurd ((ZMod.natCast_eq_zero_iff _ _).1 this.symm) (by decide +kernel)

end Graupel.Proof.Bind
