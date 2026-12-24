import Refine.FrazilLarge.Proof.Model.Number
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Refine.LargeEngine.Proof Classical
open _root_.LargeTables.Wire (Rings)

theorem gap_trace {π} {R : Rings π} {ρ : Reading R} {p} (h : Reads ρ p) (n : ℤ) :
    R.long.tr ((R.long.lane R.first - ρ.long (theta 4)) * n) = 0 := by
  have o1 : R.long.out 1 R.first = 1 := by
    have := congrFun (R.long.out_mul 1 1) R.first
    simpa [R.long.inn_one] using this
  have t1 : R.long.tr (ρ.long (theta 4)) = 1 := by
    rw [h.values.2.2.2.1]
    have e : ((traceAt .Wide 0 (theta 4) : ℤ) : ZMod (2 ^ 64)) = ((1 : ℤ) : ZMod (2 ^ 64)) := by
      have := View.theta_reads 4 1
      rw [View.cast_traceOf, mul_one] at this
      rw [this]
      haveI : Fact (2 ^ 64 ∣ pub .Wide) := ⟨dvd_rfl⟩
      have c0 := coord_one_mod (ρ := .Wide) (N := 2 ^ 64) 0
      simp [readRow, Finset.sum_range_succ] at c0 ⊢
      exact c0
    simpa using cast_wide h.values.2.1 e
  have l1 : R.long.tr (R.long.lane R.first) = 1 := by
    have := LargeTables.Ring.tr_lane R.long R.first 1
    simpa [o1] using this
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul, map_sub, l1, t1, sub_self, smul_zero]

end Refine.FrazilLarge.Model
