import Block.Proof.Core.AlgebraTry
import Block.Sets.Statement
import Block.Proof.Core.AlgebraKeying
import Common.Tools.RingConj
/-! # The row of each session has g₂ = 4 g₁ -/
noncomputable section
namespace Block.Sets
open Common Moulin MoulinUnaided Finset Classical Function
open Negacyclic (mul conj)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]

theorem row_scales (sid : ℕ) : (row sid).g₂ = 4 * (row sid).g₁ := by
  unfold row; cases setOf sid <;> rfl

end Block.Sets
