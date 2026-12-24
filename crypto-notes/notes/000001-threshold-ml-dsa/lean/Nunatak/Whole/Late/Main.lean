import Nunatak.Whole.Late.Proof.Top
import Nunatak.Whole.Bound.Main
/-! # Nunatak as a whole, with the partner of an instance fixed late: the theorems -/
namespace Nunatak.Whole.Late

theorem reduces' : Reduces := reduces
theorem merges' : Merges := merges
theorem counts' : Counts := counts
theorem realizes' : Realizes := realizes_of Bound.rare' Engine.Keygen.wireRealization Engine.wireBounded'
theorem unforgeable' : Unforgeable := unforgeable_of realizes' protocolUnforgeable65' protocolStrongUnforgeable65'
theorem atKmac' : AtKmac := unforgeable' _
end Nunatak.Whole.Late
