import Gyre.Party.Many.Proof.Mirror
/-! # The relation at the start -/
noncomputable section
namespace Gyre.Party.Many
variable [Width]
open Common Classical

theorem starts : Starts := by
  intro p κ K H E Ends gt gp v z
  constructor
  case slots => constructor <;> simp
  case first => exact ⟨[], List.nodup_nil, by simp, .nil⟩
  case shares => exact .nil
  case opened => exact fun _ _ => rfl
  all_goals simp [Desk.empty, Distinct]
end Gyre.Party.Many
