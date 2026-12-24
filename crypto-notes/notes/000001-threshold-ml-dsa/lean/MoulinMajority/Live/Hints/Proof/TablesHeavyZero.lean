import MoulinMajority.Live.Hints.Proof.TablesGen
import MoulinMajority.Live.Hints.Data
/-! # The weight of low places with hints, at the mean square 0 -/
namespace MoulinMajority.Live.Hints
open Tables
theorem heavy_zero_check : heavyCheck lineA lineB 1 11 0 78600 3796268858753858534 = true := by decide +kernel
theorem heavy_zero : heavy (fun r => lineA.getD (cls r) 0 / 2 ^ 40) (fun r => lineB.getD (cls r) 0 / 2 ^ 72) (1 / 11) 0 78600 ≤ 0.0000031402 := by
  have := heavy_le (by norm_num) heavy_zero_check
  simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at this
  exact this.trans (by norm_num)
end MoulinMajority.Live.Hints
