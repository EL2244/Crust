import Refine.Pingo.Proof.Engine.Circuit.RowsA
import Refine.Pingo.Proof.Engine.Circuit.RowsB
import Refine.Pingo.Proof.Engine.Circuit.RowsC
import Refine.Pingo.Proof.Engine.Circuit.RowsD
/-! # The ten rows -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Cc
theorem fine {d : params.Derived} {r : Coin.Row} (h : OnRow d r) : Fine r.active r.nE r.far := by
  have := h.2
  simp only [Coin.rows, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fine_3_12_5376, fine_3_12_5376, fine_5_12_5376, fine_3_12_5632, fine_4_14_5632, fine_7_12_5376, fine_7_13_5632, fine_9_13_5632,
    fine_13_14_5632, fine_17_15_5888]
end Cc

end Refine.Pingo.Eng
