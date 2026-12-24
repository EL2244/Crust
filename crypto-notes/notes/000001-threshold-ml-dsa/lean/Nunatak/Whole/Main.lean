import Nunatak.Whole.Proof.Top
import Nunatak.Engine.Keygen.Main
import Nunatak.Engine.Main
/-! # Nunatak as a whole: the theorems

Real key generation, the real preprocessing with the signers' link as bytes, and signing, against one corrupt party that
runs the network (`Whole.Statement`). -/
namespace Nunatak.Whole

theorem exact' : Exact := exact
theorem started' : Started := started
theorem splits' : Splits := splits
theorem plants' : Plants := plants
theorem realizes' : Realizes := realizes_of Engine.Keygen.realization Engine.wireBounded'
theorem unforgeable' : Unforgeable := unforgeable_of realizes' protocolUnforgeable65'
theorem strongUnforgeable' : StrongUnforgeable := strongUnforgeable_of realizes' protocolStrongUnforgeable65'
end Nunatak.Whole
