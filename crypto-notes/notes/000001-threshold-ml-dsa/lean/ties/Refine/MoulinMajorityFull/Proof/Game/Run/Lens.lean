import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Field
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Model.Bytes.Encoding
noncomputable section
namespace MoulinMajority
open Finset

theorem pack_length_size (f : Form) (v : Vals) : (pack f v).length = f.size := by
  induction f generalizing v with
  | nil => rfl
  | cons x l ih => simp [pack, ih, le, Form.size]

end MoulinMajority
end
