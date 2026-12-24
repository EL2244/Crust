import Refine.Nunatak.Proof.Joined.Tabled
import Refine.Nunatak.Proof.Joined.Mean
import Refine.Nunatak.Proof.Joined.Secure
import Refine.Nunatak.Proof.Keygen.Top
import Nunatak.Whole.Bytes.Main
/-! # The claims of the game from key generation to a signature -/
namespace Refine.Nunatak.Joined

theorem carried : Carried := carried_of (tabled_of Keygen.generates)
theorem secure : Secure := secure_of carried Nunatak.Whole.Bytes.unforgeable'

end Refine.Nunatak.Joined
