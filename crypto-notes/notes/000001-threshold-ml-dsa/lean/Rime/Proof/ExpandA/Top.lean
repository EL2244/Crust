import Rime.Proof.Box.Top
import Rime.Proof.ExpandA.Hide
import Rime.Proof.ExpandA.Join
import Rime.Proof.ExpandA.Lift
import Rime.Proof.ExpandA.Math
import Rime.Proof.ExpandA.Patch
import Rime.Proof.ExpandA.Row
import Rime.Proof.ExpandA.Slot
import Rime.Proof.ExpandA.SwapCarry
import Rime.Proof.ExpandA.Turn
import Rime.Proof.ExpandA.Wit
import Rime.Proof.Figures.Top
import Rime.Proof.HashBytes.Clean
import Rime.Proof.HashBytes.CleanRare
import Rime.Proof.HashBytes.HalfTop
import Rime.Proof.HashBytes.Laws
import Rime.Proof.HashBytes.Order
import Rime.Proof.HashBytes.Row
import Rime.Proof.HashBytes.Stray
import Rime.Proof.KeyGeneration.Top
import Rime.Proof.OpenSessions.Top
import Rime.Proof.OpenSessions.Two
import Rime.Proof.Recorded.Open
import Rime.Proof.Sessions.All
import Rime.Witness.Live.KeyEval
open Common.Hop Rime.Constants Rime.Core Rime.Recorded
namespace Rime.Wide
open Rime.Bound in
theorem claims : Claims :=
  have key := Keygen.claims
  have L : Layers := ⟨tools, key.1, key.2.1, key.2.2.1, Sess.bound tools, Sess.two tools, Sess.triesShape, Share.sessions tools,
    Share.shape, boundOpen tools, boundMasked tools, holdsOpen, holdsMasked, opens, Recorded.masked⟩
  have B : Whole.Steps := ⟨tools, Bound.bound L, Whole.sounds, Whole.tabled tools, Whole.strays tools, Whole.orders, Whole.cleans,
    Whole.rares tools, Whole.halves tools, Whole.back tools, Whole.laws, Whole.row tools lasts, Whole.behind tools lasts⟩
  have H : Steps := ⟨L, B, Hid.hides tools facts.2.2, Swap.exact tools, Patched.plants tools, Slot.slotting tools, passing tools, commutes⟩
  ⟨facts, bound H, counted_of H, quantum_of H, host, rows_of tools lasts key.2.2.2.2.1 key.2.2.2.2.2, lifts⟩
theorem witnessed : Witnessed := ⟨Swap.carried tools (Slot.slotting tools), tied, needed⟩
end Rime.Wide
