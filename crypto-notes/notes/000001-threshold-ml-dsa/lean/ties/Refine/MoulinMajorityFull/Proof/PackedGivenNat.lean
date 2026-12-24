import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Field
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Model.Bytes.Encoding
import MoulinMajority.Proof.Packed.Base
namespace Refine.MoulinMajorityFull.Packed
open MoulinMajority MoulinMajority.Packed
variable {G : Setup} (t : MoulinMajority.Task G)

theorem gotAt_off {j : Party G} {n : ℕ} (hn : n ≠ 2) (x : Bool × Bool × ℕ) (hj : j ∉ holders t x.1) : gotAt t j n x = [] := by
  unfold gotAt
  simp only [if_neg hn]
  rw [List.filter_eq_nil_iff]
  intro g _ h
  exact hj (List.mem_rotate.1 (List.mem_of_mem_drop (of_decide_eq_true h)))
end Refine.MoulinMajorityFull.Packed
