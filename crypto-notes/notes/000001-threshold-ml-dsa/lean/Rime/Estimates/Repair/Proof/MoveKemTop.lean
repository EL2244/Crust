import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Repair.Proof.MoveKemFalse
import Rime.Estimates.Repair.Proof.MoveKemTrue
import Rime.Estimates.Repair.Proof.OverSpec
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
variable [M : Caps]
theorem kems (tl : Tools) : Outlasts → Kems toLasting := fun h G T c _ _ _ A _ _ _ _ _ => le_trans (Kem.kems_one c A)
  (le_trans (h G.W.kem (Lab G) (Gift G) M.keys M.perKey ((toLasting T c).run A)) (add_le_add (Kem.kems_two c A) le_rfl))
end Rime.Estimates.Repair.Moves
