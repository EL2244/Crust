import Refine.GyreHelpedBatch.Proof.LevelsDeal
import Refine.GyreHelpedBatch.Proof.LevelsTest
import Refine.GyreHelpedBatch.Proof.Reads
/-! # The top theorem on forms, their test and masks -/
namespace Refine.GyreHelpedBatch
theorem levels : Levels := fun _ => ⟨Forms.dealsForms, Forms.testsForms reads, Forms.masks⟩
end Refine.GyreHelpedBatch
