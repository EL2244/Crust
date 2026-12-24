import Cost.Proof.LogicParts
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 200000
namespace Cost
open Classical Cost.Val Finset
open Cost.Data (code)
variable {a b k m m' n : ℕ}

abbrev pairOf' (a : ℕ) : Rep Pair := both (table (sized a)) (table (sized a))

end Cost
