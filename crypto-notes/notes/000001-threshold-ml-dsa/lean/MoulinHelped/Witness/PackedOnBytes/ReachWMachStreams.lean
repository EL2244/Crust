import MoulinHelped.Model.Bytes.Wire
import MoulinHelped.Witness.Runs.Pass
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common

structure Streams where
  (gs prf : Bytes → Bytes → Stream)
  audit : ∀ y, gs (label "audit") y = 0
  echo : ∀ y, prf (label "echo") y = 0
def side (h : Bool) (a : MoulinMajority.Twin) : ℕ := if h then a.2.val else a.1.val

end MoulinHelped.ByteMove.PkWit.R5
