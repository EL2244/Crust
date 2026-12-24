import MoulinMajority.Live.Hints.Proof.TablesGen
import MoulinMajority.Live.Hints.Data
/-! # The weight of low places with hints, at the mean square 390,000,000 -/
namespace MoulinMajority.Live.Hints
open Tables
theorem heavy_top_check : heavyCheck lineA lineB 1 11 390000000 78600 33608137785286691056 = true := by decide +kernel
theorem heavy_top : heavy (fun r => lineA.getD (cls r) 0 / 2 ^ 40) (fun r => lineB.getD (cls r) 0 / 2 ^ 72) (1 / 11) 390000000 78600 ≤ 0.0000278 := by
  have := heavy_le (by norm_num) heavy_top_check
  simp only [Nat.cast_one, Nat.cast_ofNat] at this
  exact this.trans (by norm_num)
end MoulinMajority.Live.Hints
