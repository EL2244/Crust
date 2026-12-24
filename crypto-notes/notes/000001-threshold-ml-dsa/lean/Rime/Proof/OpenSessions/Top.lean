import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.OpenSessions.BoxTop
import Rime.Proof.OpenSessions.Collide
import Rime.Proof.OpenSessions.Forge
import Rime.Proof.OpenSessions.Join
import Rime.Proof.OpenSessions.OnceTop
import Rime.Proof.OpenSessions.Pad.Top
import Rime.Proof.OpenSessions.Part
import Rime.Proof.OpenSessions.RenewSign
import Rime.Proof.OpenSessions.StoreTop
import Rime.Proof.OpenSessions.Stream
import Shared.Circuit.Base1
namespace Rime.Sess
theorem bound (T : Tools) : Bound :=
  bound_of (join stores (clashes T) onces (backs T) (pads T) (parts T) renews (boxes T) streaming_step)
end Rime.Sess
