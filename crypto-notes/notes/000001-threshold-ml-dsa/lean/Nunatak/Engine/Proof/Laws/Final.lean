import Nunatak.Engine.Proof.Laws.DeliveryProof
import Nunatak.Engine.Proof.Laws.NextProof
import Nunatak.Engine.Proof.Adder.Opened
import Nunatak.Engine.Proof.SimHop.KernelGiven
import Nunatak.Engine.Proof.Facts.Bridge
import Nunatak.Engine.Proof.Facts.Index
import Nunatak.Engine.Proof.Facts.Mod
import Nunatak.Engine.Proof.Facts.Lanes
import Nunatak.Engine.Proof.Facts.Holds
import Nunatak.Engine.Proof.Facts.Rounds
/-! # `Next` and `Delivery` from two facts of the batch

With the plain facts of the batch that this file imports, the view is uniform and `Next` and `Delivery` hold, given two more facts: which
openings a signer's values read (`Facts.Causal`), and that a signer's tables from the honest dealer's part are the
dealer's (`Facts.SameTables`). -/
namespace Nunatak.Engine.Laws
open Nunatak.Protocol
variable {F : Field₂} {M : EtaMac}

/-- The view is uniform, given which openings a signer reads. -/
theorem Setting.psi_from (hC : Facts.Causal) : Setting.Psi F M := Setting.psi_of Facts.bridge hC Facts.split Facts.mod

/-- The next value is uniform, given which openings a signer reads. -/
theorem Setting.next_from (hC : Facts.Causal) : Setting.Next F M := Setting.next_of (Setting.psi_from hC)

/-- The opened values are true, given which openings a signer reads and the tables from the dealer's part. -/
theorem Setting.opened_from (hC : Facts.Causal) (hT : Facts.SameTables) : Setting.Opened F M :=
  opened_of Facts.lanes hC hT Facts.dealerHolds Facts.signerHolds Facts.rounds

/-- The law at delivery, given which openings a signer reads and the tables from the dealer's part. -/
theorem Setting.delivery_from (hC : Facts.Causal) (hT : Facts.SameTables) : Setting.Delivery F M :=
  Setting.delivery_of Facts.bridge hC Facts.split Facts.mod (Setting.opened_from hC hT) Setting.kernelGiven
end Nunatak.Engine.Laws
