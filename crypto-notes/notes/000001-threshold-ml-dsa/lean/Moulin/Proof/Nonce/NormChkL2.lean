import Moulin.Proof.Nonce.NormDefs

open Finset
open scoped Nat

namespace Moulin.Proof.Renyi.K21.Hl4

set_option maxRecDepth 100000

theorem mid_ok : ∑ j ∈ Ico 32 40, gq 1 j ^ 2 ≤ 239 / 2 ^ 232 := by decide +kernel
theorem na_ok : ∑ j ∈ range 40, gq (if 2 ≤ j ∧ j ≤ 12 then 2 else 1) j ^ 2 ≤ 178 / 2 ^ 132 := by
  decide +kernel

end Moulin.Proof.Renyi.K21.Hl4
