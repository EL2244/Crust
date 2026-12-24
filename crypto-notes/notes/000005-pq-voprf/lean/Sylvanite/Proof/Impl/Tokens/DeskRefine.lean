import Sylvanite.Proof.Impl.Tokens.DeskRefineJoin
import Sylvanite.Proof.Impl.Tokens.DeskRefineRest
import Sylvanite.Proof.Impl.Tokens.DeskRefineVisit
import Sylvanite.Proof.Impl.Tokens.DeskRefineForget
import Sylvanite.Proof.Impl.Tokens.DeskRefineFront
import Sylvanite.Proof.Impl.Tokens.DeskRefineList
import Sylvanite.Proof.Impl.Tokens.DeskRefineKey
import Sylvanite.Proof.Impl.Tokens.DeskRefineCount
import Sylvanite.Proof.Impl.Tokens.DeskRefineRaise
import Sylvanite.Proof.Impl.Tokens.DeskRefineReply
/-! The rules of desk.rs over the simulator of whole clients are the ideal client with its simulator. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Tok.Desk

theorem refines : Refines := refines_of
  (fun p n => by
    cases p
    exacts [(n rfl).elim, @goes_look, @goes_take, @goes_bar, @goes_read, @goes_clear, @goes_marks, @goes_list, @goes_peek, @goes_hold,
      @goes_unbar, @goes_mark, @goes_key, @goes_fetch, @goes_keep, @goes_count, @goes_raise, @goes_post, @goes_shelf, @goes_barred,
      @goes_add, @goes_tally, @goes_refund, @goes_release])
  (fun op h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [@starting_0, @starting_1, @starting_3])
  @others

end Sylvanite.Tok.Desk
