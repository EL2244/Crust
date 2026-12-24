import Refine.StatelessKeygen.Proof.Forms
import Refine.StatelessKeygen.Proof.Answer
import Refine.StatelessKeygen.Proof.PartyStart
import Refine.StatelessKeygen.Proof.PartyStartStored
/-! # The claim on parties -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless

theorem claim_holds : Claim := fun w => ⟨forms, fun C law => ⟨disks law,
  ⟨fun π ids h L c hh hL hc => judge_spec (E := ⟨C, _, _⟩) law π ids h L c rfl rfl hh hL hc,
    fun x u => proved_spec law w x u, fun x u => ready_spec law w x u⟩,
  fun j u sk hu hs => ⟨new_spec law w j u sk hu hs, redraw_spec law w j u sk hu hs, after_loss_spec law w j u sk hu,
    restore_spec law w j u sk hu⟩,
  fun ids π _ _ h => ⟨answer_spec (E := ⟨C, ids, π⟩) law w h, finish_spec (E := ⟨C, ids, π⟩) law h,
    finish_named_spec (E := ⟨C, ids, π⟩) law w h,
    name_coordinator_spec (E := ⟨C, ids, π⟩) law h, rfl, published_spec h, stored_spec (E := ⟨C, ids, π⟩) law h,
    loads_spec (E := ⟨C, ids, π⟩) law h⟩⟩⟩

end Refine.StatelessKeygen
