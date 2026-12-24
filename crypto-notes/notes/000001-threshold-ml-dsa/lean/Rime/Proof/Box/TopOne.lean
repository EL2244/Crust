import Rime.Proof.Box.Call
import Rime.Proof.Box.Flip
import Rime.Proof.Box.Ghost
import Rime.Proof.Box.Join
import Rime.Proof.Box.OneEarly
import Rime.Proof.Box.OneFresh
import Rime.Proof.Box.OneJoin
import Rime.Proof.Box.OneLawReject
import Rime.Proof.Box.OneLawSamp
import Rime.Proof.End.Mu
namespace Rime.Core
theorem ends (T : Tools) : Ends := ends_of (loops T) guards (keys T) flips (ghosts T) (calls T) (solved T) (forged T)
theorem boundOpen (T : Tools) : Single.BoundOpen :=
  Single.bound_of (ends T) (Single.early T) Single.guards (Single.samples T) (Single.freshens T) (Single.rejects T) (Single.joins T)
end Rime.Core
