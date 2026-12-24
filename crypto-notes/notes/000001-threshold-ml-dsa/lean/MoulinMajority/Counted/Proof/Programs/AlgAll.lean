import MoulinMajority.Counted.Proof.Programs.AlgVals
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

instance {y : ℕ → β} {r : _root_.Cost.Rep β} [h : Ev E v y (lower (n + 1) r) c m] : Ev E v (y 0) r (ap .get c (.num 0)) (m + 1 + 1 + 2 * 1 + 1) :=
  ev_at h (ev_num 0 1) n.succ_pos
end MoulinMajority.Counted.Programs
