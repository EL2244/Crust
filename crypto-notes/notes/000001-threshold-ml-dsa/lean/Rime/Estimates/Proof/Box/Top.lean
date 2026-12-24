import Rime.Estimates.Proof.Box.ManyEarly
import Rime.Estimates.Proof.Box.ManyFresh
import Rime.Estimates.Proof.Box.ManyJoin
import Rime.Estimates.Proof.Box.ManyLate
import Rime.Estimates.Proof.Box.ManyLaw
import Rime.Estimates.Proof.Box.ManyPeel
import Rime.Estimates.Proof.Box.ManySamp
import Rime.Estimates.Proof.Box.TopOne
namespace Rime.Estimates.Rest.Core
theorem boundFlags (T : Tools) : Many.BoundFlags :=
  Many.bound_of (ends T) (Many.early T) Many.guards (Many.samples T) (Many.freshens T) Many.stages Many.rejects Many.peels (Many.joins T)
end Rime.Estimates.Rest.Core
