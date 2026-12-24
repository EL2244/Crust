import Nunatak.Whole.Kmac.Proof.Total
import Nunatak.Whole.Main
/-! # Nunatak with ideal links in key generation, with both PRF terms at KMAC: the theorems -/
namespace Nunatak.Whole.Kmac

theorem exact' : Exact := exact
theorem blind' : Blind := blind
theorem keyed' : Keyed := keyedTerms
theorem keys' : Keys := keys
theorem perRun' : PerRun := perRun
theorem queries' : Queries := queries
theorem fewer' : Fewer := fewer
theorem askReads' : AskReads := askReads
theorem handedReads' : HandedReads := handedReads
theorem runReads' : RunReads := runReads
theorem total' : Total := total
theorem unforgeable' : Unforgeable := unforgeable_of Whole.unforgeable'
theorem strongUnforgeable' : StrongUnforgeable := strongUnforgeable_of Whole.strongUnforgeable'
theorem atKmac' : AtKmac := ⟨unforgeable' _, strongUnforgeable' _⟩
end Nunatak.Whole.Kmac
