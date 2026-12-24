import OnBinary.Lifted
import OnBinary.Steps
import OnBinary.Refuse
import OnProgram.Refine
import Runs.CarryFacts
/-! What the binaries carry. -/
namespace MlDsa.OnBinary
open Lang Processor
open OnProgram (entry)

theorem carries {ε : Type} {code : ε → Proc} (he : ∀ e, code e ∈ OnProgram.entries) (i : Bool) :
    Ends.Carries (signer code i) code (binShows code i) (binHashes i) :=
  ⟨implements he i, real he i, wipes he i, shell he i, Ends.extends_of (shell he i)⟩
theorem verify_mem (_ : Unit) : PCode.verify ∈ OnProgram.entries := by simp [OnProgram.entries]
theorem carried (i : Bool) : Ends.Carries (signer entry i) entry (binShows entry i) (binHashes i) := carries OnProgram.entry_mem i
theorem sponged (i : Bool) : Ends.Sponged (place i) (signer entry i) entry (binSponge i) := sponged_of OnProgram.entry_mem i

end MlDsa.OnBinary
