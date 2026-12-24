import Refine.Nunatak.Proof.Keygen.Top
import Refine.Nunatak.Proof.Keygen.Bound.Gated
import Refine.Nunatak.Proof.Keygen.Bound.Returns
import Refine.Nunatak.Proof.Keygen.Bound.Secure
/-! # The game of key generation with bound broadcasts, from the claims on the public calls -/
namespace Refine.Nunatak.Keygen.Bound

theorem returned_of (D : Keygen.Bound) : Returns := returns_of generates D
theorem gated_from (D : Keygen.Bound) : Gated := gated_of generates D
theorem carried_from (D : Keygen.Bound) : Carried := carried_of (steps generates D)
theorem secure_from (D : Keygen.Bound) : Secure := secure_of (carried_from D) (clashes_of (steps generates D))

end Refine.Nunatak.Keygen.Bound
