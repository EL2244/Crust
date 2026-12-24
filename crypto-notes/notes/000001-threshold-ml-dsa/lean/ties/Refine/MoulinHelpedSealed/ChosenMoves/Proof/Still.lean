import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Plan
import Refine.MoulinHelpedSealed.Proof.Still
/-! # The steps of a machine draw nothing, and only a start makes ciphertexts -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes.ChosenMoves
open MoulinHelped.Sealed.OnBytes (Steps Want want)
open MoulinHelped.Sessions (Still Need still_answered still_send still_hear)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

/-- The program draws nothing and leaves the wallet. -/
def Hushed : Acts G α → Prop | .ret _ => True | .draw .. => False | .ask x k => noted x = false ∧ ∀ r, Hushed (k r)
structure Hush (p : Acts G α) : Prop where out : Hushed p
theorem Hush.ret (a : α) : Hush (pure a : Acts G α) := ⟨trivial⟩
theorem Hush.bind {p : Acts G α} {f : α → Acts G β} (h : Hush p) (h' : ∀ a, Hush (f a)) : Hush (p >>= f) := by
  show Hush (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact h.1.elim
  | ask z k ih => exact ⟨h.1.1, fun v => (ih v ⟨h.1.2 v⟩).1⟩
theorem Hush.map {p : Acts G α} (f : α → β) (h : Hush p) : Hush (f <$> p) := h.bind fun _ => .ret _
theorem Hush.each {n : ℕ} {f : Fin n → Acts G α} (h : ∀ j, Hush (f j)) : Hush (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .ret _
theorem Hush.via {Z : Type} {W : Z → Type} {p : Prog Z W α} {r : (z : Z) → Acts G (W z)} (h : Still p) (h' : ∀ z, Hush (r z)) : Hush (p.via r) := by
  induction p with
  | ret a => exact .ret _
  | draw q k ih => exact h.1.elim
  | ask z k ih => exact Hush.bind (p := r z) (h' z) fun v => ih v ⟨h.1 v⟩
theorem Hush.both {p : Acts G α} (h : Hush p) : NoDraw p ∧ Law.Calls noted p 0 := by
  induction p with
  | ret a => exact ⟨trivial, trivial⟩
  | draw q k ih => exact h.1.elim
  | ask z k ih => exact ⟨fun v => (ih v ⟨h.1.2 v⟩).1, by rw [h.1.1]; exact le_rfl, fun v => by rw [h.1.1]; exact (ih v ⟨h.1.2 v⟩).2⟩
theorem hush_wish {x : Wish G} (h : noted x = false) : Hush (wish x) := ⟨h, fun _ => trivial⟩
theorem hush_old (κ : Ring G) {p : Steps G α} (h : Still p) : Hush (old κ p) := .via h fun _ => hush_wish rfl
theorem still_asking (own : OutputShares) (p : PostCommit G α) : Still (asking own p) := by
  induction p with
  | ask x k ih =>
    cases x with
    | store => exact (ih _).map _
    | _ => exact (still_answered _).bind ih
  | _ => exact .ret _
variable (i : Party G) (t : Task G) (m : Sessions.Memory G)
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
variable (W : Wire G) (a : Held G)
theorem hush_needs (u) (x : Need G) : Hush (a.needs i W u x) := by
  cases x with
  | stream => exact hush_wish rfl
  | _ => exact hush_old _ (Calm.still_needs ..)
theorem hush_tags (f v b) : Hush (a.tags i W f v b) := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.tags; split
  exacts [Hush.each fun _ => by exact hush_old _ (Calm.still_want (.tag ..)), .ret _]
theorem hush_greet (h : ¬ (a.proc.t matches .reshare ..)) (nonces cts list own) : Hush (a.greet i W nonces cts list own) := by
  refine (hush_wish rfl).bind fun _ => ?_
  split
  · exact .ret _
  exact (hush_old _ (Calm.still_want _)).bind fun _ => (hush_old _ (Calm.still_want _)).bind fun _ =>
    Hush.bind (by generalize a.proc.t = t at h ⊢; cases t <;> first | exact .ret _ | exact (h rfl).elim) fun _ => (Hush.via (still_dealt ..) (hush_needs _ _ _ _)).bind fun _ => .ret _
theorem hush_reply (r handed tags sum list own) : Hush (a.reply i W r handed tags sum list own) := by
  have rep (w u) : Hush ((replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs i W u)) :=
    .via (still_replied ..) (hush_needs _ _ _ _)
  have old' (x : Want G) : Hush (old a.ring (want x)) := hush_old _ (Calm.still_want _)
  have due (s) : Hush (sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th s y))) := by cases sum; exacts [.ret _, old' _]
  unfold Sealed.OnBytes.ChosenMoves.Seat.reply Sealed.OnBytes.ChosenMoves.Seat.drop Sealed.OnBytes.ChosenMoves.Seat.ends
  dsimp only
  repeat' first | exact .ret _ | exact old' _ | exact due _ | exact rep .. | exact hush_tags .. | exact hush_wish (x := .wide ..) rfl | refine Hush.bind ?_ fun _ => ?_ | split
theorem hush_take (h : ¬ (a.proc.t matches .reshare ..) ∨ a.proc.depth ≠ 0) (armed x) : Hush (a.take i W armed x) := by
  cases x with
  | layer x =>
    unfold Sealed.OnBytes.ChosenMoves.Seat.take Sealed.OnBytes.ChosenMoves.Seat.drop; dsimp only
    repeat' first | exact .ret _ | exact hush_reply .. | exact (hush_old _ (Calm.still_take ..)).map _ | split
  | greet =>
    unfold Sealed.OnBytes.ChosenMoves.Seat.take; dsimp only; split_ifs with c
    exacts [hush_greet _ _ _ (h.resolve_right fun u => u c.2.1) .., .ret _]
theorem hush_reads (y) : Hush (a.reads i W y) := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.reads; dsimp only
  repeat' first | exact .ret _ | exact (hush_old _ (Calm.still_reads ..)).map _ | split
end Refine.MoulinHelpedSealed.ChosenMoves
