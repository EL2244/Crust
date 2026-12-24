import Refine.GlazeEngine.Statement
import Refine.GlazeEngine.Proof.Session
import Refine.GlazeEngine.Proof.Box
import Refine.GlazeEngine.Proof.Composed
import Refine.GlazeEngine.Proof.Game
import Refine.GlazeEngine.Proof.Honest
import Refine.GlazeEngine.Proof.Law
import Refine.GlazeEngine.Proof.Forms
import Refine.GlazeEngine.Proof.Traced
/-! # The crate glaze-engine: the theorems -/
namespace Refine.GlazeEngine
theorem computes [glaze_engine.Ext] : Computes := ⟨Prog.places, Prog.meet, requests, pools⟩
theorem on_lattice [glaze_engine.Ext] : Lattice := ⟨seats, boxed, expands⟩
theorem joins : Joins := ⟨composed, inGame, delivers⟩
theorem honest : Honest := ⟨poolEnds, deals, law, forms⟩
theorem whole [glaze_engine.Ext] : Whole := ⟨returns, traced, spoke⟩
end Refine.GlazeEngine
