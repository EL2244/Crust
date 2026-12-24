import Graupel.Proof.TwoWholeWideCountControl
import Graupel.Proof.UpCountLate
open Common.Hop Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Counts calls_lot calls_opens calls_test calls_then handle steps_of unmarked)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up
open Common (Layer onBelow Nothing)
open Common.Hop (Weigh)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Rosters)
variable {E : Engine} {S : Setup E} (R : Rosters S) (N : Links S) (C : Caps) (α : Type) {d a w : ℕ}

attribute [local irreducible] Late.look
theorem calls_looking {c : Held.Ask S → Bool} (s : Late C S) (st y) : Law.Calls (onBelow c) (s.look st y) 0 := by
  rcases Classical.em (∃ x h, s.lots.stage h = .opened st (y, x)) with h | h
  · rw [Late.look, dif_pos h]; trivial
  · rw [Late.look, dif_neg h]; exact calls_call _ le_rfl
theorem steps_toHanded {c : Held.Ask S → Bool}
    (up : ∀ z, Law.Calls (onBelow c) (call (Sum.inl (Held.Ask.sum (.ora z) 0 0)) : Lower C S _) d)
    (sent : ∀ x : Held.Ask S, ¬ x.isOra → Law.Calls (onBelow c) (call (Sum.inl x) : Lower C S _) a) (room : a + 3 * d ≤ w) :
    (toHanded R N C α).Steps Op.isOra (onBelow c) (fun _ => True) w := by
  have le : a ≤ w := by omega
  have looks (s : Late C S) (P st L) : Law.Calls (onBelow c) (s.looks P st L) 0 := by
    unfold Late.looks; exact calls_each (n := 0) fun k => calls_ite (calls_looking C s _ _) trivial
  have opening (s : Late C S) (h x) : Law.Calls (onBelow c) (s.opening h x) 0 := Law.calls_map.2 (calls_opens ..)
  have sum (U) (x : Up.Sums.Call) (hx : ¬ x.isOra) : Law.Calls (onBelow c) (summed (C := C) (S := S) U x) a :=
    sent (.sum x ..) hx
  refine steps_of (fun _ => ?_) (fun x s hx => Law.calls_map.2 ?_) fun _ _ => trivial
  · exact calls_le (up _) (fun _ => calls_add (up _) fun _ => calls_add (m := 0) (up _) fun _ => trivial) (by omega)
  rcases x with z | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | _ | ⟨t, B⟩ | ⟨t, W, m⟩ | _ | _ | x
  · exact (hx rfl).elim
  all_goals simp only [imitating]
  · cases Option.filter _ (handle (C := C) (E := E) none r)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases handle (C := C) (E := E) none r
    · trivial
    · refine calls_le (n := a) (calls_ite ?_ (Law.calls_map.2 (calls_sample _))) (fun _ => opening ..) le
      exact calls_le (looks ..) (fun _ => calls_add (m := 0) (sum _ _ Bool.false_ne_true) fun _ _ _ => trivial) (by omega)
  · exact calls_then (calls_test _ (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) ..) (Nat.zero_le _)
  · cases t.handle (C := C)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases t.handle (C := C)
    · trivial
    · refine calls_le (n := a) (calls_ite ?_ (calls_sample _)) (fun _ => opening ..) le
      exact calls_le (looks ..) (fun _ => calls_add (m := 0) (sum _ _ Bool.false_ne_true) fun _ => trivial) (by omega)
  · exact Law.calls_map.2 (calls_ite (calls_then (sum _ _ Bool.false_ne_true) le) (calls_sample _))
  · exact Law.calls_map.2 (calls_ite (fun _ _ => calls_then (sum _ _ Bool.false_ne_true) le) fun _ _ _ _ => trivial)
  · exact calls_then (sent _ (by cases x <;> exact Bool.false_ne_true)) le
theorem counts_toHanded : Counts (toHanded R N C α) Op.isOra Held.Ask.isOra (max · 2) 3 1 where
  some := ⟨(Classical.arbitrary _, ⟨.start _, 0, [], 0, 0, fun _ _ => none, fun _ _ _ => none, 0, fun _ => none, []⟩)⟩
  profile x s hx := by
    rcases x with (z | y) | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases hx
    · exact ⟨call (Sum.inl (Held.Ask.sum (.ora z) 0 0)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · refine ⟨s.2.lots.read cell y.1 y.2, Functor.map_map .., fun k => weigh_mono (n := 2) ?_ (le_max_right ..)⟩
      unfold Commit.State.read; cases s.2.lots.place y.1 y.2
      exacts [trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  calls := steps_toHanded R N C α (d := 1) (a := 0) (fun _ => calls_one _) (fun _ hx => calls_call _ (unmarked hx)) le_rfl
  sends := steps_toHanded R N C α (d := 0) (a := 1) (fun _ => calls_call _ le_rfl) (fun _ _ => calls_one _) le_rfl
theorem through : Through := fun C E S R N α A u M b m => by
  have k := counts_control R N C α; have k' := counts_toHanded R N C α
  have s := k.sent m
  exact ⟨k'.gains s le_rfl (k.gains m le_rfl b), fun i => Law.calls_mono (k'.sent s i) (one_mul _).le⟩
end Graupel.Proof.Two.Whole.Wide
