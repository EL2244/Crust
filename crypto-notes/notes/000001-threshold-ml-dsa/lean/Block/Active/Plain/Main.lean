import Block.Active.Plain.Proof
import Block.Active.Main
/-! # The theorems on the win that reads no command to reshare, on real messages -/
namespace MoulinBlock.Active.Plain.Main
theorem same : Same := Plain.same
theorem covered : Covered := Plain.covered
theorem figure : Figure := Plain.figure Active.Main.figure
end MoulinBlock.Active.Plain.Main
