import Steps.KeptFacts
import Steps.KeptAll
import MoulinBinary.Joined
/-! From Ran to Ended. -/
namespace Threshold.Moulin.Free
open Lang Processor

/-- **Where Ran holds, the call ends.** -/
theorem ran_ends {ε : Type} {B : Binary ε} {code : ε → Lang.Proc} {e ins Q} (h : Ran B code e ins Q) : Ended B code e ins Q := fun P junk s O r => by
  have k := h P junk s O r
  refine ⟨_, ⟨_, (Call.ends_or _ _ s).resolve_right fun z => ?_, rfl⟩, k⟩
  have v : B.kept code e P ins junk false O s = [.fault] := congrArg (settle _) z
  rw [v] at k
  cases k.2
end Threshold.Moulin.Free
