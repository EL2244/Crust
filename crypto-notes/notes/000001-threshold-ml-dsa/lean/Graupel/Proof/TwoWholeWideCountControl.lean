import Graupel.Proof.TwoWholeWidePlan
import Graupel.Proof.UpCountBase
open Common.Hop Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Counts calls_digest calls_steer calls_streams calls_then steer steps_of tests unmarked)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Common
open Graupel.Proof.Two.Up
open Common (Layer onBelow Nothing)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Rosters)
variable {E : Engine} {S : Setup E} (R : Rosters S) (N : Links S) (C : Caps) (α : Type) {d a w : ℕ}

theorem steps_control {c : Op C S ⊕ Empty → Bool} (up : ∀ z, Law.Calls c (asking (C := C) (S := S) z) d)
    (sent : ∀ x : Op C S, ¬ x.isOra → Law.Calls c (op x) a) (room : 128 * a + 32 * d ≤ w) :
    (Reductions.control R N C α).Steps Call.isOra c (fun _ => True) w := by
  have le : a ≤ w := by omega
  have tests (P st L x) : Law.Calls c (tested (C := C) (S := S) P st L x) (128 * a) :=
    Law.calls_map.2 (calls_each fun _ => calls_ite (sent _ Bool.false_ne_true) trivial)
  refine steps_of (fun _ => trivial) (fun x s hx => Law.calls_map.2 ?_) fun _ _ => trivial
  cases x
  case pass x => cases x <;> exact calls_ite (calls_then (sent _ Bool.false_ne_true) le) trivial
  all_goals simp only [answer]
  case ora => exact (hx rfl).elim
  case b1 => exact calls_ite (calls_then (sent _ Bool.false_ne_true) le) trivial
  case b2 => split; exacts [calls_ite (calls_then (sent _ Bool.false_ne_true) le) trivial, trivial]
  case b3 =>
    split
    · refine calls_le (m := 32 * d) (tests ..) (fun y => ?_) room
      cases y
      · trivial
      · exact calls_le (up _) (fun _ => calls_add (m := 0) (calls_streams up ..) fun _ => trivial) (by omega)
    · trivial
  case b4 =>
    split
    · split; exacts [calls_then (sent _ Bool.false_ne_true) le, trivial]
    · trivial
  case bind => trivial
  case ready => trivial
  case w1 => split; exacts [calls_ite (calls_then (calls_digest up ..) (by omega)) trivial, trivial]
  case steer =>
    split
    · refine calls_le (m := 32 * d) (tests ..) (fun y => ?_) room
      cases y; exacts [trivial, Law.calls_map.2 (calls_steer up ..)]
    · trivial
  all_goals split; exacts [calls_then (sent _ Bool.false_ne_true) le, trivial]
theorem counts_control : Counts (Reductions.control R N C α) Call.isOra Op.isOra id 32 128 where
  some := ⟨(Classical.arbitrary _, ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩)⟩
  profile x s hx := by
    cases x <;> try cases hx
    exact ⟨op (.ora _), rfl, fun _ => weigh_below rfl le_rfl⟩
  calls := steps_control R N C α (d := 1) (a := 0) (fun _ => calls_one _) (fun _ hx => calls_call _ (unmarked hx)) le_rfl
  sends := steps_control R N C α (d := 0) (a := 1) (fun _ => calls_call _ le_rfl) (fun _ _ => calls_one _) le_rfl
end Graupel.Proof.Two.Whole.Wide
