import Refine.SeedEngine.Statement.RunCalls
import Refine.SeedEngine.Proof.Full.Firm
import Refine.SeedEngine.Proof.Full.Runs.Check
import Refine.SeedEngine.Proof.Full.Runs.Early
import Refine.SeedEngine.Proof.Full.Runs.Grow
/-! # The calls of runs -/
namespace Refine.SeedEngine.Batch.Full
open Code

theorem runCalls_holds : RunCalls := by
  refine fun W => ⟨run_eq W, fun c => ⟨fun i π h => ?_, fun r h => ?_, fun L ψ μ r h => ?_, fun e r h => ?_, fun r h => ?_, verdict_eq c,
    fun h => ?_⟩⟩ <;> obtain ⟨n, f, ok, hc⟩ := h.firm
  · exact named_eq f i π
  · exact tag_eq f r
  · refine early_eq W f L ψ μ r fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [ok.1.1.1, ok.2.1.1.1.1, ok.2.1.2.1.1, ok.2.2.1.1]
  · exact late_eq W f e r ok (by simp only [Call.cost] at hc; omega)
  · exact check_eq W f r (by simp only [Call.cost] at hc; omega)
  · exact growCall_eq W f

end Refine.SeedEngine.Batch.Full
