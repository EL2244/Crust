import Rime.BoundSessions.Proof.ExpandA.Lift
import Rime.BoundSessions.Proof.ExpandA.Patch
import Rime.BoundSessions.Proof.ExpandA.Slot
import Rime.BoundSessions.Proof.ExpandA.Turn
import Rime.BoundSessions.Proof.ForgeRow
import Rime.BoundSessions.Proof.HashBytes.HalfTop
import Rime.BoundSessions.Proof.HashBytes.Order
import Rime.BoundSessions.Proof.HashBytes.Stray
import Rime.BoundSessions.Proof.Join
import Rime.BoundSessions.Proof.KeyGeneration.Top
import Rime.BoundSessions.Proof.Sessions.TopOf
import Rime.BoundSessions.Witness.Live.KeyEval
import Rime.Proof.Box.Top
import Rime.Proof.ExpandA.Hide
import Rime.Proof.ExpandA.Math
import Rime.Proof.Figures.Top
import Rime.Proof.OpenSessions.Two
open Common.Hop Rime.BoundSessions.Bound Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Keygen.NP.Hid
export Rime.Keygen.NP.Hid (H)
end Rime.BoundSessions.Keygen.NP.Hid
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound
export Rime.Bound (Four)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (Hid.hides Swap.exact facts)
end Rime.BoundSessions.Wide
namespace Rime.BoundSessions.Wide.Slot
export Rime.Wide.Slot (back)
end Rime.BoundSessions.Wide.Slot
namespace Rime.BoundSessions.Wide.Swap
export Rime.Wide.Swap (exact)
end Rime.BoundSessions.Wide.Swap
namespace Rime.BoundSessions
open Rime.BoundSessions.Bound (Layers) in
theorem held : Wide.Steps :=
  have key := Keygen.claims
  have L : Layers := ⟨tools, key.1, key.2.1, key.2.2.1, Sess.two tools, Core.boundMasked tools, Constants.holdsMasked⟩
  have B : Whole.Steps := ⟨tools, Whole.tabled tools, Whole.strays tools, Whole.orders, Whole.rares tools, Whole.halves tools,
    Whole.back tools⟩
  ⟨L, B, Rime.Wide.Hid.hides tools Rime.Wide.facts.2.2, Rime.Wide.Swap.exact tools, Wide.Patched.plants tools,
    Wide.Slot.slotting tools, Wide.passing tools, Wide.commutes⟩
theorem oneToOne : Whole.OneToOne := fun ρ hρ _ w =>
  ⟨fun h => Whole.oneMasked hρ w h.1 h.2.2, entryBytes_ofFour w,
    fun j _ e => sized_ofFour (e ▸ Whole.fourLength_le (rows_few ρ hρ).1 j)⟩
theorem claims_of (sessions : Share.Sessions) (loosens : Loosens) (passed : Passed) (led : Led) :
    Claims ∧ Whole.Claims ∧ Wide.Claims ∧ ForgeRows :=
  have H : Steps := ⟨held, sessions, loosens, passed⟩
  have kem := Keygen.claims.2.2.2.2.1; have prf := Keygen.claims.2.2.2.2.2
  ⟨⟨bound H, counted_of H, quantum_of H, rows_of tools lasts led kem prf, sides_of tools kem prf, tags, host⟩,
    ⟨Whole.bound H, Whole.counted_of H, Whole.quantum_of H, Whole.row tools lasts, Whole.laws, met, Whole.host,
      Whole.shape, Whole.behind tools lasts, Whole.lifts, oneToOne, Whole.shared⟩,
    ⟨Wide.bound H, Wide.counted_of H, Wide.quantum_of H, Wide.rows_of tools lasts led kem prf, Wide.host, Wide.lifts⟩, forgeRows_of led⟩
end Rime.BoundSessions
