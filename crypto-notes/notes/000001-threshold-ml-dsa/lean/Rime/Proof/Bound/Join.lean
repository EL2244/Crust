import Rime.Proof.Bound.Bound
import Rime.Proof.Bound.Names
import Rime.Proof.Bound.Row
import Rime.Proof.Bound.RowSide
import Rime.Proof.Box.Top
import Rime.Proof.Figures.Top
import Rime.Proof.OpenSessions.Top
import Rime.Proof.OpenSessions.Two
import Rime.Proof.Recorded.Open
import Rime.Proof.Recorded.Zero
import Rime.Witness.Live.KeyEval
open Rime.Constants Rime.Core Rime.Recorded
namespace Rime.Bound
theorem claims_of (key : Keygen.Claims) (masked : Share.Sessions) : Claims :=
  have H : Layers := ⟨tools, key.1, key.2.1, key.2.2.1, Sess.bound tools, Sess.two tools, Sess.triesShape, masked, Share.shape,
    boundOpen tools, boundMasked tools, holdsOpen, holdsMasked, opens, Recorded.masked⟩
  ⟨bound H, counted_of H, quantum_of H, host, rows_of tools Common.Hop.lasts key.2.2.2.2.1 key.2.2.2.2.2, names,
    sides_of tools key.2.2.2.2.1 key.2.2.2.2.2⟩
end Rime.Bound
