import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Eval
import MoulinMajority.Sealed.OnBytes.Proof.NodesStill
/-! # The steps of a machine draw nothing -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

theorem still_wish (x : Wish G) : Still (wish x) := ⟨fun _ => trivial⟩
theorem still_old (κ : Ring G) {p : Steps G α} (h : Still p) : Still (old κ p) := h.via fun x => still_wish (.old κ x)
theorem still_list {f : α → Acts G β} (h : ∀ a, Still (f a)) (l : List α) : Still (l.mapM f) := ⟨noDraw_mapM (fun a => (h a).1) l⟩
theorem still_asking (own : OutputShares) (p : PostCommit G α) : Still (asking own p) := by
  induction p with
  | ask x k ih =>
    cases x with
    | store => exact (ih _).map _
    | _ => exact (still_answered _).bind ih
  | _ => exact .ret _
variable (i : Party G) (t : Task G) (m : Memory G)
theorem still_onward (a p) : Still (onward t m a p) :=
  Still.bind ((still_asking _ p).via fun z => .call (Need.ora z)) fun _ => (still_send ..).bind fun _ => .ret _
theorem still_dealt : Still (dealt i t) :=
  Still.bind (Still.each fun j => Still.bind (.call (Need.stream _ j true)) fun _ => Still.bind (.call (Need.stream _ j false)) fun _ => .ret _) fun _ =>
    (still_send ..).bind fun _ => .ret _
theorem still_entered (share rid w a κ) : Still (entered i t m share rid w a κ) := by
  cases t
  exacts [still_onward .., .ret _, still_onward ..]
theorem still_replied (share rid w r handed tags) : Still (replied i t m share rid w r handed tags) := by
  unfold replied; split
  · refine (still_hear ..).bind fun y => ?_
    rcases y with _ | y | p
    exacts [.ret _, .ret _, still_onward ..]
  · refine (still_hear ..).bind fun y => ?_
    rcases y with _ | y | p
    · exact .ret _
    · exact .ret _
    cases p with
    | done κ => exact still_entered ..
    | _ => exact (still_send ..).map _
  · exact .ret _
variable (W : Wire G) (a : Seat G)
theorem still_needs' (u) (x : Need G) : Still (a.needs i W u x) := by
  cases x with
  | stream => exact still_wish _
  | _ => exact still_old _ (still_needs ..)
theorem still_tags (f v b) : Still (a.tags i W f v b) := by
  unfold Seat.tags; split
  exacts [Still.each fun _ => still_old _ (still_want _), .ret _]
theorem still_context (t : Task G) (parts) : Still (contextOf t parts) := by
  unfold contextOf; split_ifs
  exacts [(still_wish _).map _, .ret _]
theorem still_admits (t : Task G) (ab parts) : Still (admits t ab parts) := (still_wish _).bind fun _ => (still_wish _).bind fun _ => .ret _
theorem still_greet (nonces cts list own) : Still (a.greet i W nonces cts list own) := by
  refine (still_wish _).bind fun _ => ?_
  split
  · exact .ret _
  exact (still_old _ (still_want _)).bind fun _ => (still_old _ (still_want _)).bind fun _ => (still_context ..).bind fun _ => ((still_dealt ..).via (still_needs' _ _ _ _)).bind fun _ => .ret _
theorem still_reply (r handed tags sum list own) : Still (a.reply i W r handed tags sum list own) := by
  have rep (w u) : Still ((replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs i W u)) :=
    (still_replied ..).via (still_needs' _ _ _ _)
  have old' (x : Want G) : Still (old a.ring (want x)) := still_old _ (still_want _)
  have due (s) : Still (sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th s y))) := by cases sum; exacts [.ret _, old' _]
  unfold Seat.reply Seat.drop Seat.ends
  dsimp only
  repeat' first | exact .ret _ | exact old' _ | exact due _ | exact rep .. | exact still_tags .. | exact still_wish (.wide ..) | refine Still.bind ?_ fun _ => ?_ | split
theorem still_seat (armed x) : Still (a.take i W armed x) := by
  cases x with
  | layer x =>
    have ite {γ} {c : Prop} [Decidable c] {p q : Acts G γ} (h : Still p) (h' : Still q) : Still (if c then p else q) := by split_ifs; exacts [h, h']
    unfold Seat.take; dsimp only
    refine ite ((still_old _ (still_take ..)).map _) ?_
    split
    exacts [ite (still_reply ..) (.ret _), ite (.ret _) (.ret _), .ret _]
  | greet =>
    unfold Seat.take; dsimp only; split_ifs
    exacts [still_greet .., .ret _]
theorem still_reads' (y) : Still (a.reads i W y) := by
  unfold Seat.reads; dsimp only; split
  exacts [(still_old _ (still_reads ..)).map _, .ret _]
theorem still_give' (d : Desk G) (p x) : Still (d.give i W p x) := by
  unfold Desk.give; split
  swap; · exact .ret _
  refine (still_seat ..).bind fun y => ?_
  split <;> exact .ret _
theorem still_desk (d : Desk G) (x) : Still (d.step i W x) := by
  unfold Desk.step
  split
  · exact .ret _
  · exact .ret _
  · split
    · have ite {γ} {c : Prop} [Decidable c] {p q : Acts G γ} (h : Still p) (h' : Still q) : Still (if c then p else q) := by split_ifs; exacts [h, h']
      exact ite ((still_admits ..).bind fun _ => ite (.ret _)
        ((still_wish _).bind fun _ => Still.bind (still_list (fun _ => by exact still_wish (.send ..)) _) fun _ => .ret _)) (.ret _)
    · exact .ret _
  · exact .ret _
  · exact still_give' ..
  · refine Still.bind ?_ fun _ => (still_give' ..).bind fun _ => .ret _
    cases d.procs _
    exacts [.ret _, still_reads' ..]
end MoulinMajority.Sealed.OnBytes.ChosenMoves
