import Refine.Nunatak.Proof.Whole.Inv
import Refine.Nunatak.Proof.Whole.RunExchange
/-! # An import of Inv and RunExchange: this file declares nothing -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak

variable (P : Parts) (W : Words64) {Y : Scene} (F : Y.Fair)
include P W F

end Refine.Nunatak.Whole
