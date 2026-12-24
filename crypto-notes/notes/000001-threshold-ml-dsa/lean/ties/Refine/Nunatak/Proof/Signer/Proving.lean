import Refine.Nunatak.Proof.Signer.ProvingStart
import Refine.Nunatak.Proof.Signer.ProvingRead
import Refine.Nunatak.Proof.Signer.ProvingLevel
import Refine.Nunatak.Proof.Signer.ProvingWrite
import Refine.Nunatak.Proof.Check.All
/-! # The two proofs of the exchange -/
namespace Refine.Nunatak.Engine.Exchange

theorem proofs [nunatak.Ext] : Proofs := ⟨Check.gf_laws, Check.checks _ _ Check.gf_laws.1, relations⟩

end Refine.Nunatak.Engine.Exchange
