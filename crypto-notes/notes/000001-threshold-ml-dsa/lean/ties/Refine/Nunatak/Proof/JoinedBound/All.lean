import Refine.Nunatak.Proof.JoinedBound.Tabled
import Refine.Nunatak.Proof.JoinedBound.Mean
import Refine.Nunatak.Proof.JoinedBound.Secure
import Refine.Nunatak.Proof.JoinedBound.Link
import Refine.Nunatak.Proof.Keygen.Bind.Top
/-! # The claims from key generation over the design's links to a signature, with no premise -/
namespace Refine.Nunatak.Joined.Bound

theorem carried : Carried := carried_of (tabled_of Keygen.generates Keygen.bound)
theorem secure : Secure := secure_of carried
theorem linked : Linked := linked_of counted
theorem securePrf : SecurePrf := securePrf_of secure linked

end Refine.Nunatak.Joined.Bound
