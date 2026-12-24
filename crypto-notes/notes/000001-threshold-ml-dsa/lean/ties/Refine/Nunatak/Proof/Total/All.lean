import Refine.Nunatak.Proof.Total.Main
import Refine.Nunatak.Proof.Total.Signer
import Refine.Nunatak.Proof.Dealer.All
import Refine.Nunatak.Proof.Signer.Signs
import Refine.Nunatak.Proof.Signer.Open
/-! # Totals, from the claims on the dealer and the signers -/
namespace Refine.Nunatak
open Engine

theorem totals_from (H₁ : Engine.Dealt) (H₂ : Exchange.Signs) (H₃ : Exchange.Begun) : Totals :=
  totals_of fun W C => ⟨Alive C, engineOk W H₁ H₂ H₃ C⟩
theorem totals : Totals := totals_from Engine.dealt Exchange.signs Exchange.begun

end Refine.Nunatak
