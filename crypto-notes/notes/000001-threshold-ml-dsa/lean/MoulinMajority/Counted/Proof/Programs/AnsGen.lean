import MoulinMajority.Counted.Proof.Programs.AnsTest
open Cost Moulin
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Programs.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {E : Library}
  {s₀ s₁ u₀ u₁ r₀ r₁ T x m : ℕ} {t v : Val} {c : Code}

instance [h : Ev E v x (sized 585) c m] : Ev E v (tail x Moulin.P) (sized 2) (.comp tailC (.pair c (.num Moulin.P))) (m + 45 + 1 + 7080 + 1) :=
  tail_ev.at h (ev_num _ _)
theorem has_bytes (y : Bytes) : Has (sized (code y).size) (Cost.pack y) (num (Cost.pack y)) := ⟨rfl, le_rfl⟩
end MoulinMajority.Counted.Programs.Ans
