import Refine.Yedoma.Statement.KeyLines
import Refine.Yedoma.Proof.Linked
/-! # The lines of key generation -/
namespace Refine.Yedoma.Proof
open Deal Keygen

theorem keyLines : KeyLines := fun L p n V H T x m => by
  obtain ⟨c, d, o, o'⟩ := H.dealing
  have F := (H.slots.2 x m).1
  have t := fun L' => linesTied L.dealing n V L' _ _ d o o' H.bound.1 H.bound.2
  rw [← c]
  refine ⟨fun l hl => ((t _ F.lines.1 T l hl).1 F.lines.2.2.1).1, fun e l hl => ?_⟩
  obtain ⟨a, b⟩ := (t _ F.lines.2.1 T l hl).2 F.lines.2.2.2.1
  exact a.trans (by rw [b F.early e])

end Refine.Yedoma.Proof
