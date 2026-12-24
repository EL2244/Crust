import Refine.Nunatak.Proof.Whole.Step
import Refine.Nunatak.Proof.Game.Moves
/-! # The calls of signing as moves of the game with real batches -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak

theorem matched_step (P : Parts) (W : Words64) {Y : Scene} (m) : Matched Y (.step m) :=
  have called : @Code.Called Y.C.O Y.K Y.C.sign := fun p => (@P.parties W Y.C.sign Y.C.O Y.K p Y.C.signs).2
  matched_step_of called m fun _ firm => (@Code.steps_all _ _ _ _ Y.C.sign called firm m).1

end Refine.Nunatak.Whole
