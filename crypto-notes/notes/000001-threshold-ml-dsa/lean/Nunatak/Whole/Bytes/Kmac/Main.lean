import Nunatak.Whole.Bytes.Kmac.Proof.Total
import Nunatak.Whole.Bytes.Main
/-! # Nunatak as a whole over bytes, with the PRF terms for the streams at KMAC: the theorems -/
namespace Nunatak.Whole.Bytes.Kmac

theorem exact' : Exact := exact
theorem blind' : Blind := blind
theorem terms' : Terms := terms
theorem keyed' : Keyed := keyedTerms
theorem keys' : Keys := keys
theorem perRun' : PerRun := perRun
theorem queries' : Queries := queries
theorem gap' : Gap := gap
theorem runReads' : RunReads := runReads
theorem total' : Total := total
theorem realizes' : Realizes := realizes_of Bytes.realizes'
theorem unforgeable' : Unforgeable := unforgeable_of Bytes.unforgeable'
theorem atKmac' : AtKmac := unforgeable' _
end Nunatak.Whole.Bytes.Kmac
