import Refine.Yedoma.Statement.Code
import Refine.Yedoma.Statement.Holds
/-! # The seal on Low, on the engine's code -/
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std yedoma Refine.SeedEngine Refine.SeedEngine.Batch

/-- **On the engine's code, a sealed run has its guards and seals Low.** In a run in work under a sealed profile all online parties guard
the plan. If the profile is flat and fixed, each piece of Low is the reply of a sealed place in the round that follows the last reply. -/
def SealsLow : Prop := ∀ [seed_engine.Ext] aes (h : Holder) (f : Flight), f.Good (sight aes) h → h.p.Sealed →
  let P := (show seed_engine.run.Run from f.run).plan
  guards P = f.script.online.val ∧ (f.script.stage = .low → h.p.flat ∧ h.p.fixed → f.script.pieces ≠ [] ∧ ∀ u ∈ f.script.pieces,
    ∃ i < P.steps.val.length, (step P i).public = some u ∧ (step P i).round.val = f.script.done + 1 ∧ Sealed P i)

end Refine.Yedoma.Joined
