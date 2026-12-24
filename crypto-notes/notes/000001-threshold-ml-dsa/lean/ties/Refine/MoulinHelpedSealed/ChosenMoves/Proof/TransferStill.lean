import MoulinHelped.Sealed.OnBytes.ChosenMoves.Process
import Refine.MoulinHelpedSealed.Proof.Still
/-! # The steps of a machine draw nothing -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes.ChosenMoves
open MoulinHelped.Sealed.OnBytes (Steps Want want)
open MoulinHelped.Sessions (Still Need still_answered still_send still_hear)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

theorem quiet_wish (x : Wish G) : Still (wish x) := ⟨fun _ => trivial⟩
theorem quiet_old (κ : Ring G) {p : Steps G α} (h : Still p) : Still (old κ p) := h.via fun _ => quiet_wish _
theorem quiet_asking (own : OutputShares) (p : PostCommit G α) : Still (asking own p) := by
  induction p with
  | ask x k ih =>
    cases x with
    | store => exact (ih _).map _
    | _ => exact (still_answered _).bind ih
  | _ => exact .ret _
variable (i : Party G) (t : Task G) (m : Sessions.Memory G)
theorem quiet_onward (a p) : Still (onward t m a p) :=
  Still.bind ((quiet_asking _ p).via fun z => .call (Need.ora z)) fun _ => (still_send ..).bind fun _ => .ret _
theorem quiet_dealt : Still (dealt i t) :=
  Still.bind (Still.each fun j => Still.bind (.call (Need.stream _ j true)) fun _ => Still.bind (.call (Need.stream _ j false)) fun _ => .ret _) fun _ =>
    (still_send ..).bind fun _ => .ret _
theorem quiet_entered (share rid w a κ) : Still (entered i t m share rid w a κ) := by
  cases t
  exacts [quiet_onward .., .ret _, quiet_onward ..]
theorem quiet_replied (share rid w r handed tags) : Still (replied i t m share rid w r handed tags) := by
  unfold replied; split
  · refine (still_hear ..).bind fun y => ?_
    rcases y with _ | y | p
    exacts [.ret _, .ret _, quiet_onward ..]
  · refine (still_hear ..).bind fun y => ?_
    rcases y with _ | y | p
    · exact .ret _
    · exact .ret _
    cases p with
    | done κ => exact quiet_entered ..
    | _ => exact (still_send ..).map _
  · exact .ret _
variable (W : Wire G) (a : Seat G)
theorem quiet_needs (u) (x : Need G) : Still (a.needs i W u x) := by
  cases x with
  | stream => exact quiet_wish _
  | _ => exact quiet_old _ (Calm.still_needs ..)
theorem quiet_tags (f v b) : Still (a.tags i W f v b) := by
  unfold Seat.tags; split
  exacts [Still.each fun _ => by exact quiet_old _ (Calm.still_want (.tag ..)), .ret _]
theorem quiet_context (parts) : Still (contextOf t parts) := by
  unfold contextOf; split_ifs
  exacts [(quiet_wish _).map _, .ret _]
theorem quiet_greet (nonces cts list own) : Still (a.greet i W nonces cts list own) := by
  refine (quiet_wish _).bind fun _ => ?_
  split
  · exact .ret _
  exact (quiet_old _ (Calm.still_want _)).bind fun _ => (quiet_old _ (Calm.still_want _)).bind fun _ => (quiet_context ..).bind fun _ =>
    ((quiet_dealt ..).via (quiet_needs _ _ _ _)).bind fun _ => .ret _
theorem quiet_reply (r handed tags sum list own) : Still (a.reply i W r handed tags sum list own) := by
  have rep (w u) : Still ((replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs i W u)) :=
    (quiet_replied ..).via (quiet_needs _ _ _ _)
  have old' (x : Want G) : Still (old a.ring (want x)) := quiet_old _ (Calm.still_want _)
  have due (s) : Still (sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th s y))) := by cases sum; exacts [.ret _, old' _]
  unfold Seat.reply Seat.drop Seat.ends
  dsimp only
  repeat' first | exact .ret _ | exact old' _ | exact due _ | exact rep .. | exact quiet_tags .. | exact quiet_wish (.wide ..) | refine Still.bind ?_ fun _ => ?_ | split
theorem quiet_take (armed x) : Still (a.take i W armed x) := by
  cases x with
  | layer x =>
    unfold Seat.take Seat.drop; dsimp only
    repeat' first | exact .ret _ | exact quiet_reply .. | exact (quiet_old _ (Calm.still_take ..)).map _ | split
  | greet =>
    unfold Seat.take; dsimp only; split_ifs
    exacts [quiet_greet .., .ret _]
theorem quiet_reads (y) : Still (a.reads i W y) := by
  unfold Seat.reads; dsimp only
  repeat' first | exact .ret _ | exact (quiet_old _ (Calm.still_reads ..)).map _ | split
theorem quiet_give (d : Desk G) (p x) : Still (d.give i W p x) := by
  unfold Desk.give
  split
  swap; · exact .ret _
  refine (quiet_take ..).bind fun y => ?_
  split <;> exact .ret _
theorem quiet_desk (d : Desk G) (x) : Still (d.step i W x) := by
  rcases x with c | x
  · cases c <;> exact .ret _
  cases x with
  | start p t s parts =>
    rw [Desk.step]; split
    · split
      swap; · exact .ret _
      refine Still.bind ((quiet_wish _).bind fun _ => (quiet_wish _).bind fun _ => .ret _) fun _ => ?_
      split
      exacts [.ret _, (quiet_wish _).bind fun _ => Still.bind (Calm.still_mapM (fun _ => by exact quiet_wish (.send ..)) _) fun _ => .ret _]
    · exact .ret _
  | copy => exact .ret _
  | give => exact quiet_give ..
  | feed p y =>
    refine Still.bind ?_ fun _ => (quiet_give ..).bind fun _ => .ret _
    cases d.procs _
    exacts [.ret _, quiet_reads ..]
end Refine.MoulinHelpedSealed.ChosenMoves
