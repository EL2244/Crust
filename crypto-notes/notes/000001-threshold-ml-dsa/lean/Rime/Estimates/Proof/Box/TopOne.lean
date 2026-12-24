import Rime.Estimates.Proof.Box.Call
import Rime.Estimates.Proof.Box.Flip
import Rime.Estimates.Proof.Box.Ghost
import Rime.Estimates.Proof.Box.Join
import Rime.Estimates.Repair.Proof.Stock.ForgeMu
namespace Rime.Estimates.Rest.Core
theorem enters (T : Tools) : Enters := fun F φ B fit w => ⟨hinted_loop T fit w B, unguard F φ _ w B⟩
theorem ends (T : Tools) : Ends :=
  ends_of (enters T) (keys T) (blinds T) (loops T) guards flips (ghosts T) (calls T) (solved T) (forged T)
end Rime.Estimates.Rest.Core
