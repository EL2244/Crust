import MoulinMajority.Sealed.Adaptive.Party
import MoulinMajority.Sessions.Proof.Bound
/-! # The step of a party draws nothing -/
open Common
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Sessions (Still)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V α β O Q : Type} {R : Q → Type}
theorem still_answered (x : Ask) : Still (answered x) := by
  have h (y : Bytes) : Still (hash y) := .call _
  cases x with
  | offsets r A mu wt =>
    rw [answered]
    refine .map _ (.each fun τ => ?_)
    cases wt τ
    · exact .ret _
    · rw [Option.elim_some]; unfold pickOffset
      exact (Still.each fun _ => (h _).map _).bind fun _ => (Still.each fun _ => (h _).map _).bind fun _ => .ret _
  | spend key A msg => rw [answered]; unfold digest; exact (h _).bind fun _ => (h _).bind fun _ => .ret _
  | matrix | weights => exact .call _
  | _ => exact .ret _
theorem still_asked (p : PostCommit G β) : Still (asked p) := by
  induction p with
  | ask x k ih => exact (still_answered x).bind ih
  | _ => exact .ret _
theorem still_hear (t late) (a : Run G O O Q R β) (r handed tags) : Still (hear t late a r handed tags) := by
  unfold hear; split
  exacts [Still.bind (Still.each fun _ => by exact .call _) fun _ => .ret _, .ret _]
theorem still_send (t late) (a : Run G O O Q R β) (p) : Still (send t late a p) := by
  cases p with
  | send s k =>
    unfold send; dsimp only; split_ifs
    exacts [Still.bind (Still.each fun _ => by exact .call _) fun _ => .ret _, .ret _]
  | _ => exact .ret _
theorem still_goOn (t : Task G) (a p) : Still (proceed t a p) :=
  Still.bind ((still_asked p).via fun z => .call (Need.ora z)) fun _ => still_send ..
theorem still_step (level) (i : Party G) (l c m k) (x : Threshold.Command (types G V) ⊕ In G) : Still (step level i l c m k x) := by
  unfold step; split
  · unfold begin; split_ifs
    exacts [Still.bind (Still.each fun j => Still.bind (.call (Need.stream _ j true)) fun _ => Still.bind (.call (Need.stream _ j false)) fun _ => .ret _) fun _ =>
      (still_send ..).bind fun _ => .ret _, .ret _]
  · cases m.phases 0
    · exact .ret _
    show Still (sign ..); unfold sign; split
    · split_ifs
      exacts [(still_goOn ..).bind fun _ => .ret _, .ret _]
    · exact .ret _
  · split
    · exact .ret _
    split
    · refine (still_hear ..).bind fun y => ?_
      rcases y with _ | y | y
      exacts [.ret _, .ret _, (still_goOn ..).bind fun _ => .ret _]
    split
    swap; · exact .ret _
    refine (still_hear ..).bind fun y => ?_
    rcases y with _ | y | p
    · exact .ret _
    · exact .ret _
    cases p with
    | done κ =>
      show Still (commit ..); unfold commit; dsimp only; split
      exacts [(still_goOn ..).bind fun _ => .ret _, .ret _]
    | _ => exact (still_send ..).map _
  · exact .ret _
  · exact .ret _
end MoulinMajority.Adaptive.Sessions
