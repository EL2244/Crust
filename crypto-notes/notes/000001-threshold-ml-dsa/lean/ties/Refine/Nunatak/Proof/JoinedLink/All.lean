import Refine.Nunatak.Proof.JoinedLink.Top
import Refine.Nunatak.Proof.Joined.Mean
import Refine.Nunatak.Proof.Joined.Secure
import Refine.Nunatak.Proof.Keygen.Top
import Nunatak.Whole.Bytes.Main
/-! # The claims on the forged MAC, with no premise -/
namespace Refine.Nunatak.Joined

theorem linked : Linked := linked_of (Nunatak.Engine.Keygen.Wire.realizes_of Nunatak.Engine.Keygen.simulation)
theorem securePrf : SecurePrf :=
  securePrf_of (secure_of (carried_of (tabled_of Keygen.generates)) Nunatak.Whole.Bytes.unforgeable') linked

end Refine.Nunatak.Joined
