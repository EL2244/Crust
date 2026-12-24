import Nunatak.Engine.Proof.Posterior.Redraw
import Nunatak.Engine.Proof.Laws.Final
import Nunatak.Engine.Proof.Facts.Causal
import Nunatak.Engine.Proof.Facts.Dealer
/-! # The signing fields may be drawn afresh: the closed claims -/
namespace Nunatak.Engine.Posterior
open Nunatak.Protocol

/-- The two forms of the box agree on runs in order. -/
theorem boxAgree_all (F : Field₂) (M : EtaMac) : BoxAgree F M :=
  boxAgree (Laws.Setting.next_from Facts.causal) (Laws.Setting.delivery_from Facts.causal Facts.sameTables) (Facts.causal.1 F M)
/-- **The signing fields may be drawn afresh.** -/
theorem redrawHop : RedrawHop := redrawHop_of boxAgree_all
end Nunatak.Engine.Posterior
