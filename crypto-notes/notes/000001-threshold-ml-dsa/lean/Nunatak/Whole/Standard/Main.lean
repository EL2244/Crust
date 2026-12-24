import Nunatak.Whole.Standard.Proof
import Nunatak.Whole.Signed.Late.Main
/-! # Nunatak at the standard's public key: the theorems -/
namespace Nunatak.Whole.Standard

theorem same' : Same := same
theorem signing' : Signing := signing_of protocolUnforgeable' protocolStrongUnforgeable'
theorem unforgeable' : Unforgeable := unforgeable_of Signed.Late.realizes' signing'
end Nunatak.Whole.Standard
