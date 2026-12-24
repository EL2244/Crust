import Rime.Proof.Box.ManyEarly
import Rime.Proof.Box.ManyFresh
import Rime.Proof.Box.ManyJoin
import Rime.Proof.Box.ManyLate
import Rime.Proof.Box.ManyLaw
import Rime.Proof.Box.ManyPeel
import Rime.Proof.Box.ManySamp
import Rime.Proof.Box.TopOne
namespace Rime.Core
theorem boundMasked (T : Tools) : Many.BoundMasked :=
  Many.bound_of (ends T) (Many.early T) Many.guards (Many.samples T) (Many.freshens T) Many.stages Many.rejects Many.peels (Many.joins T)
end Rime.Core
