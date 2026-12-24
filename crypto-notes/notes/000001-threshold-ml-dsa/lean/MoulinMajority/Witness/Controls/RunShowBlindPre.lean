import MoulinMajority.Witness.Controls.RunShowWalkBlind
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def TablesOk (w : World G3) : Prop :=
  (w.tables.map (·.1)).Nodup ∧ ∀ q ∈ w.tables, ∃ a ∈ w.runs, a.transcript.past ≠ [] ∧ a.transcript.sid = some q.1
def PreW (w : World G3) : Prop :=
  (∀ q ∈ w.committed, q.1.1.receivers ≠ ∅) ∧ TablesOk w ∧ w.runs.length ≤ G3.maxRuns ∧ ∀ a ∈ w.runs, a.transcript.task.Ok
def PreBound' (mem : Member) (lock : Bool) : Prop := ∀ T δ (A : Prog (Move G3) Move.Reply Fp) (w : World G3),
  PreW w → valR mem lock T δ A (w, s1) ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹

theorem preW_empty : PreW World.empty :=
  ⟨fun _ h => by simp [World.empty] at h, ⟨by simp [World.empty], fun _ h => by simp [World.empty] at h⟩,
    by simp [World.empty, G3], fun _ h => by simp [World.empty] at h⟩

theorem redrawnPays_of' {mem : Member} {lock : Bool} (h : PreBound' mem lock) : RedrawnPays mem lock :=
  fun T δ => h T δ A2 World.empty preW_empty

end MoulinMajority.Ablation.Game
