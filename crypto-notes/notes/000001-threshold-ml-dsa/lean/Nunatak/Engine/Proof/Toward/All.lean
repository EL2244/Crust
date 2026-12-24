import Nunatak.Engine.Proof.Toward.Signer
import Nunatak.Engine.Proof.Facts.Causal
import Nunatak.Engine.Proof.Facts.Dealer
/-! # The proofs toward a corrupt signer can be simulated

The two steps from the host that computes every value toward a corrupt signer to the host that simulates the dealer's proof and
the honest signer's proof. -/
namespace Nunatak.Engine

theorem dealerProofHop : DealerProofHop := dealerProofHop_of Facts.sameTables Facts.dealerHolds

theorem signerProofHop : SignerProofHop := Toward.signerProofHop_of Facts.sameTables Facts.causal
end Nunatak.Engine
