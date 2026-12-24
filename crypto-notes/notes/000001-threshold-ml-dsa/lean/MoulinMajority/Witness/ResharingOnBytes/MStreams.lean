import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common

structure Streams where
  (gs prf : Bytes → Bytes → Stream)
  audit : ∀ y, gs (label "audit") y = 0
  echo : ∀ y, prf (label "echo") y = 0
def side (h : Bool) (a : Twin) : ℕ := if h then a.2.val else a.1.val

end MoulinMajority.ByteMove.Hand
