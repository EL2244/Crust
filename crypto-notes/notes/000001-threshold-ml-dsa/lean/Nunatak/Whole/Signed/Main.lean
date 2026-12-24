import Nunatak.Whole.Signed.Proof.Top
import Nunatak.Whole.Signed.Proof.Links
import Nunatak.Whole.Bytes.Kmac.Main
import Nunatak.Engine.Keygen.Main
/-! # Nunatak as a whole, with signed broadcasts in key generation: the theorems -/
namespace Nunatak.Whole.Signed

theorem reduces' : Reduces := reduces_of Engine.Keygen.signedStrips Engine.Keygen.signedBinds Engine.Keygen.bindOnePair
theorem counts' : Counts := counts
theorem signs' : Signs := signs_of Engine.Keygen.signedCounts
theorem rare' : Rare := rare_of Engine.Keygen.signedBirthday
theorem realizes' : Realizes := realizes_of reduces' rare' Bytes.Kmac.realizes'
theorem unforgeable' : Unforgeable := unforgeable_of reduces' rare' Bytes.Kmac.unforgeable'
theorem atKmac' : AtKmac := unforgeable' _
theorem atMldsa' : AtMldsa := atMldsa
end Nunatak.Whole.Signed
