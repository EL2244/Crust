import Rime.BoundSessions.Proof.Bound.Row
import Rime.BoundSessions.Proof.ExpandA.Join
import Rime.BoundSessions.Proof.ExpandA.Lift
import Rime.BoundSessions.Proof.ExpandA.Patch
import Rime.BoundSessions.Proof.ExpandA.Slot
import Rime.BoundSessions.Proof.ExpandA.Turn
import Rime.BoundSessions.Proof.HashBytes.Clean
import Rime.BoundSessions.Proof.HashBytes.CleanRare
import Rime.BoundSessions.Proof.HashBytes.HalfTop
import Rime.BoundSessions.Proof.HashBytes.Laws
import Rime.BoundSessions.Proof.HashBytes.Order
import Rime.BoundSessions.Proof.HashBytes.Row
import Rime.BoundSessions.Proof.HashBytes.Stray
import Rime.BoundSessions.Proof.KeyGeneration.Top
import Rime.BoundSessions.Proof.Sessions.Fit
import Rime.BoundSessions.Statement.LateKeys
import Rime.BoundSessions.Witness.Live.KeyEval
namespace Rime.BoundSessions.Wide
export Rime.Wide (of)
end Rime.BoundSessions.Wide
namespace Rime.BoundSessions
open Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model Rime.BoundSessions.Bound
theorem kem_late {ρ : Row} {W : World ρ.n} (weak C' ld r j i) (B : Inner ρ W) :
    cca W.kem (kemDistinguisher weak C' ld r j i B) = cca W.kem (kemDistinguisherLate weak C' ld r j i B) :=
  (Tool.Hyb.cca_late _ _ _ _ _).symm
theorem lateRows : LateRows := fun _ h _ _ _ _ f _ r => Wide.rowKemLate tools Hop.lasts Keygen.claims.2.2.2.2.1 (fit h f) r
end Rime.BoundSessions
