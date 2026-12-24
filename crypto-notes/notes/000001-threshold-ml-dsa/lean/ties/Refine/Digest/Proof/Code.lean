import Refine.Digest.Statement
import Rust.Std.Spec

/-! # The 20-bit code -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest

@[step] theorem code_spec (z : U64) (hz : z.val ≤ 1048182) :
    digits.code z ⦃ r => r.val = Digest.code z.val ⦄ := by
  unfold digits.code Digest.code
  split
  · have : z.val < 2 ^ 19 := by scalar_tac
    rw [if_pos this]
    simp
  · have : ¬ z.val < 2 ^ 19 := by scalar_tac
    step*

@[step] theorem uncode_spec (y : U64) (hy : y.val < 2 ^ 20) :
    digits.uncode y ⦃ r => r.val = Digest.uncode y.val ⦄ := by
  unfold digits.uncode Digest.uncode
  step*

end Refine.Digest
