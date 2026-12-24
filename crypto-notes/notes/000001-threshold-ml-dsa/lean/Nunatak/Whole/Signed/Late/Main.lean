import Nunatak.Whole.Signed.Late.Proof
import Nunatak.Whole.Signed.Main
import Nunatak.Whole.Late.Main
/-! # Nunatak as a whole, with signed broadcasts, by instances: the theorems -/
namespace Nunatak.Whole.Signed.Late

theorem wider' : Wider := wider
theorem back' : Back := back
theorem reduces' : Reduces := reduces
theorem counts' : Counts := counts
theorem realizes' : Realizes := realizes_of Signed.rare' Engine.Keygen.wireRealization Engine.wireBounded'
theorem unforgeable' : Unforgeable := unforgeable_of realizes' protocolUnforgeable65' protocolStrongUnforgeable65'
theorem atKmac' : AtKmac := unforgeable' _
end Nunatak.Whole.Signed.Late
