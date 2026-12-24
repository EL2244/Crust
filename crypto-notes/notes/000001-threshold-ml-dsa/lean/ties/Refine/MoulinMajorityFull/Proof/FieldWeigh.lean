import Mathlib
/-! # The sums that weigh computes, on plain lists

weigh goes in blocks. The sum of a block is read off coefficient by coefficient, as a dot product of the block with
that coefficient of the powers. The sum of a later block is multiplied by the power of r that the earlier values have
used. The lemmas say that these steps give the whole sum. -/
namespace Refine.MoulinMajorityFull
open Finset
variable {B K : Type} [CommRing B] [CommRing K] [Algebra B K]

/-- The sum of r^(k + 1) times value k of v, with k counted from 0. -/
def weighed (r : K) (v : List B) : K := ∑ k ∈ range v.length, v.getD k 0 • r ^ (k + 1)

@[simp] theorem weighed_nil (r : K) : weighed r ([] : List B) = 0 := by simp [weighed]

theorem weighed_append (r : K) (a b : List B) : weighed r (a ++ b) = weighed r a + r ^ a.length * weighed r b := by
  unfold weighed
  rw [List.length_append, sum_range_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [List.getD_append _ _ _ _ (mem_range.1 hk)]
  · refine sum_congr rfl fun k hk => ?_
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, mul_smul_comm, ← pow_add]
    ring_nf

theorem weighed_values {d : ℕ} (e : K ≃ₗ[B] (Fin d → B)) (r : K) (w : List B) :
    e.symm (fun c => ∑ j ∈ range w.length, e (r ^ (j + 1)) c * w.getD j 0) = weighed r w := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, weighed, map_sum]
  funext c
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

end Refine.MoulinMajorityFull
