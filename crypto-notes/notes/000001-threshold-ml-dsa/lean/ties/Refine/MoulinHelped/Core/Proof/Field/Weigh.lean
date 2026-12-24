import Refine.MoulinHelped.Core.Statement.Readings.Fields
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
namespace Refine.Helped
open Rust moulin_core
open Finset
variable {B K : Type} [CommRing B] [CommRing K] [Algebra B K]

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

theorem weighed_range (r : K) (n : ℕ) (f : ℕ → B) :
    weighed r ((List.range n).map f) = ∑ k ∈ range n, f k • r ^ (k + 1) := by
  unfold weighed
  rw [List.length_map, List.length_range]
  refine sum_congr rfl fun k hk => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp
end Refine.Helped
