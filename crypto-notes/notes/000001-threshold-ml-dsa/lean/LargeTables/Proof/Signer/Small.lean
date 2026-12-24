import LargeTables.Proof.Signer.Plan

/-! # No error is known, so the strict walk is the walk -/
noncomputable section
namespace LargeTables.Signer
open Common Common.KeyOnly Function Classical MoulinTables
variable {F : Form} {p : Profile}

theorem walk_strict (ok : Fine F) (ball : Seed → Out) (k : Public) (test : Test F) (s : Early F p) (l : Listing p) (xs : List Position) :
    ∀ live plans, earlyWalk ball k test False s l xs live plans = earlyWalk ball k test True s l xs live plans := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x rest ih => intro live plans; simp only [earlyWalk, ih, ok.small.1, ok.small.2, and_self, not_true, and_false]

theorem stepSmall : StepSmall := by
  intro F p N ball k test ok D
  have e : earlyAnswer (p := p) ball k test False = earlyAnswer ball k test True := by
    funext x s; cases x <;> simp only [earlyAnswer, walk_strict ok]
  simp only [early, e, le_refl]

end LargeTables.Signer
