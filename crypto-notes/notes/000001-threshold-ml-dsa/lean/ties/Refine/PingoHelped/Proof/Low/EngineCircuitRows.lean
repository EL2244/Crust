import Refine.Pingo.Proof.Engine.Circuit.Rows
import Refine.PingoHelped.Proof.Low.EngineDefs
import Refine.PingoHelped.Proof.Low.EngineRowsA
import Refine.PingoHelped.Proof.Low.EngineRowsB
import Refine.PingoHelped.Proof.Low.EngineRowsC
import Refine.PingoHelped.Proof.Low.EngineRowsD
import Refine.PingoHelped.Proof.Low.EngineRowsE
/-! # The twenty rows -/
namespace Refine.PingoHelped.Eng.Cc
open Refine.Pingo.Eng.Cc pingo _root_.Pingo
theorem fine {d : params.Derived} {r : Coin.Row} (h : OnRow d r) : Fine r.active r.nE r.far := by
  have := h.2
  simp only [PingoHelped.rows, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fine_3_12_5376, fine_3_12_5376, fine_3_13_5632, fine_4_13_5632, fine_4_13_5632, fine_4_14_5632,
    fine_5_15_5888, fine_7_13_5632, fine_9_13_5632, fine_5_14_5632, fine_5_15_5888, fine_9_14_5632, fine_6_15_5888,
    fine_13_13_5632, fine_7_15_5888, fine_7_17_6144, fine_17_14_5632, fine_6_13_5632, fine_9_14_5632, fine_12_14_5632]

end Refine.PingoHelped.Eng.Cc
