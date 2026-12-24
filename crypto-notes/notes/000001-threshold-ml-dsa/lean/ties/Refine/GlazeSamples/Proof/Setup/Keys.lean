import Refine.GlazeSamples.Proof.Setup.Keys.Commit
import Refine.GlazeSamples.Proof.Setup.Keys.Hold
/-! # Step 6 is that of the text -/
namespace Refine.GlazeSamples.Keys
open _root_.Refine.GlazeSamples.Keys.Own

theorem claim : Claim := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨values_runs, own_runs, commit_spec, hold_runs⟩

end Refine.GlazeSamples.Keys
