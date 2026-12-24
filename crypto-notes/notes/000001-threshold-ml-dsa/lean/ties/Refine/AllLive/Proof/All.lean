import Refine.AllLive.Proof.Dealer
import Refine.AllLive.Proof.Party.Load
import Refine.AllLive.Proof.Party.Commit
import Refine.AllLive.Proof.Party.Flag
import Refine.AllLive.Proof.Party.Respond
import Refine.AllLive.Proof.Coordinator.Committed
import Refine.AllLive.Proof.Coordinator.Flagged
import Refine.AllLive.Proof.Coordinator.Responded
/-! # All claims on calls, at the relations of Links -/
noncomputable section
namespace AllLive.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O)
include hX

theorem claims : Claims φ O (links φ O) :=
  ⟨find_spec, enrol_claim hX, deal_claim hX, read_claim hX, load_claim hX, commit_claim hX, reveal_claim hX, flag_claim hX,
    respond_claim hX, foreign_claim⟩
theorem desk_claims : CoordinatorClaims φ O (links φ O) (IsDesk φ O) :=
  ⟨desk_committed_claim, desk_foreign_claim, desk_reveal_claim hX, desk_revealed_claim hX, desk_flagged_claim hX,
    desk_responded_claim, desk_passed_claim⟩
theorem reads : Reads O (links φ O) where
  signer_group x := (spec_ok _).2 rfl
  public_key r _ g rec h := (spec_ok _).2 ((congrArg bytes (deref_val _)).trans h.pk)
  row r _ g rec h := (spec_ok _).2 h.row
  sizes := sizes_spec
  pad_of := ⟨pad_draw_spec, pad_spec⟩
  coin := accept_spec
  admissible := steer_admissible_spec
  offset k _ h := steer_offset_spec k h
  steers := steers_spec hX
omit X hX in
theorem refines_calls : Refines := fun φ O _ h => ⟨links φ O, IsDesk φ O, claims h, desk_claims h, reads h⟩
end AllLive.Tie
