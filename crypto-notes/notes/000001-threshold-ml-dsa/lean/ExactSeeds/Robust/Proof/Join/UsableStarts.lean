import ExactSeeds.Robust.Proof.Join.Rel
/-! # The first states of the two games stand side by side -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup

theorem starts_hold : Starts := by
  intro Γ G J h H E cap a s hid S F
  constructor
  case tape => exact ⟨rfl, rfl⟩
  case tidy => constructor <;> simp [Left.start, first, Inner'.start]
  case desks => constructor <;> simp [Left.start, Right.start, first, Inner'.start, Robust.State.start, Engine.Mem.start]
  case known => exact ⟨rfl, iff_of_true rfl rfl⟩
  case said => rfl
  case tally => exact ⟨rfl, fun _ _ => trivial⟩
  case key => exact fun _ _ _ _ => rfl
  case party =>
    intro i
    constructor
    case salts => exact ⟨rfl, rfl⟩
    case books => exact .nil
    case notes => rfl
    case tasks => exact fun _ => .nil
    case ended => exact .nil
    case minds => constructor <;> simp [Left.start, Right.start, Quiet.start, Setup.State.start, Robust.State.start]
    case usable => constructor <;> simp [Left.start, Quiet.start, Setup.State.start, Robust.State.start, Notes.start]
    all_goals simp [Left.start, Right.start, first, Inner'.start, Quiet.start, Setup.State.start, Robust.State.start]
  all_goals simp [Left.start, Right.start, first, Inner'.start, Quiet.start, Setup.State.start, Robust.State.start, Engine.Mem.start, Closed,
    Notes.start]
end ExactSeeds.Robust.Join.Proof
