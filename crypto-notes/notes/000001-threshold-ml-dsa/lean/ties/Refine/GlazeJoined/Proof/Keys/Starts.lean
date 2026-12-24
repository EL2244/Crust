import Refine.GlazeJoined.Proof.Keys.Answers
import Refine.Glaze.Proof.Start.Code
import Refine.Glaze.Proof.Start.Sharp
/-! # The starts of the code have the 21 bits of the model -/
namespace Refine.GlazeJoined
open Glaze.Start (reciprocal root)

theorem answers [glaze.Ext] : Answers reciprocal root := Glaze.Start.computes
theorem starts : Glaze.Game.Starts reciprocal root := fun a h j =>
  ⟨(Glaze.Start.sharp a).1 (fun j => ⟨(h j).1, (h j).2.1⟩) j, (Glaze.Start.sharp a).2 (fun j => ⟨le_trans (by norm_num) (h j).1, (h j).2.1⟩) j⟩

end Refine.GlazeJoined
