import Steps.Play
import Processor.Finite
/-! The chosen programs follow the relation. -/
namespace Threshold.Processor

variable {ι ε : Type} (B : ι → Binary ε) (code : ε → Lang.Proc)
theorem chosen_plays : Plays B code (chosen B code) ∧ Strict B code (chosen B code) :=
  ⟨fun x e ins O _ h => h.result ▸ call_events_gives (B x.1) code x.2 O e ins,
    fun x e ins O h => Call.result_never h ▸ call_events_gives (B x.1) code x.2 O e ins⟩
/-- **For all binaries there is a program that follows the relation and counts a call that never stops as a fault.** -/
theorem callee {ι ε : Type} (B : ι → Binary ε) (code : ε → Lang.Proc) : ∃ X, Plays B code X ∧ Strict B code X := ⟨_, chosen_plays B code⟩

end Threshold.Processor
