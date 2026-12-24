import Nunatak.Whole.Bound.Proof.Top
import Nunatak.Whole.Bytes.Kmac.Main
import Nunatak.Engine.Keygen.Main
/-! # Nunatak as a whole, with a check that binds a run: the theorems -/
namespace Nunatak.Whole.Bound

theorem reduces' : Reduces := reduces_of Engine.Keygen.bindBinds Engine.Keygen.bindOnePair
theorem counts' : Counts := counts
theorem rare' : Rare := rare_of Engine.Keygen.bindBirthday
theorem realizes' : Realizes := realizes_of reduces' rare' Bytes.Kmac.realizes'
theorem unforgeable' : Unforgeable := unforgeable_of reduces' rare' Bytes.Kmac.unforgeable'
theorem atKmac' : AtKmac := unforgeable' _
end Nunatak.Whole.Bound
