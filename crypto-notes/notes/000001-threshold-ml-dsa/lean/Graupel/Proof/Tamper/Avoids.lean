import Graupel.Proof.Tamper.Counts
import Graupel.Proof.Tamper.Plan
import Graupel.Proof.Top.NumThrough
import Graupel.Proof.TwoWholeWideMoreCount
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the layers send no step of resharing and no list -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Up (calls_then calls_digest calls_steer calls_streams calls_lot calls_opens calls_test handle)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Rosters Ask)

section
variable {I Q α I' Q' α' D D' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {m : Q → Bool} {m' : Q' → Bool}
/-- The layer makes no call that m' marks, unless it answers a call that m marks. -/
structure Free (L : Layer I R α I' R' α') (m : Q → Bool) (m' : Q' → Bool) : Prop where
  (first : ∀ i, Law.Calls (onBelow m') (L.first i) 0) (host : ∀ x s, ¬ m x → Law.Calls (onBelow m') (L.host x s) 0)
  last : ∀ a s, Law.Calls (onBelow m') (L.last a s) 0
theorem Free.run (h : Free L m m') {A} (u : ∀ i, Law.Calls m (A i) 0) (i) : Law.Calls m' (L.run A i) 0 := by
  have serve (p : Prog Q R α) (v : Law.Calls m p 0) (s) : Law.Calls (onBelow m') (p.serve L.host s) 0 := by
    induction p generalizing s with
    | ret a => trivial
    | draw q k ih => exact fun b hb => ih b (v b hb) s
    | ask x k ih =>
      exact calls_add (m := 0) (h.host x s fun e => by simpa [e] using v.1) fun r => ih r.1 (by simpa using v.2 r.1) r.2
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (calls_add (m := 0) (h.first i) fun y =>
    calls_add (m := 0) (serve _ (u _) _) fun r => h.last ..)) _
theorem Free.passing (h : Free L m m') {o no lost} {down : D → D'} {move} (u : ∀ d s, Law.Calls (onBelow m') (move d s) 0) :
    Free (passing L o no lost down move) (onBelow m) (onBelow m') := by
  refine ⟨fun i => Law.calls_map.2 (calls_widen (h.first i)), fun x s hx => ?_, fun a s =>
    calls_lastLate (L := wider L D') a s (calls_widen (h.last ..))⟩
  rcases x with x | d <;> simp only [Tamper.passing, late] <;> split_ifs
  exacts [Law.calls_map.2 (calls_widen (h.host x _ hx)), trivial, trivial,
    Law.calls_map.2 ⟨le_rfl, fun _ => Law.calls_map.2 (calls_widen (u ..))⟩]
end

section
open Graupel.Proof.Two.Whole.Wide
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) (C : Sign.Caps) (α : Type)
/-- The steps of resharing and the lists, at each of the three interfaces. -/
def hands : Ask S → Bool | .hand _ | .list .. => true | _ => false
def handsOp {C : Sign.Caps} : Op C S → Bool | .pass x => hands x.ask | _ => false
def handsCall {C : Sign.Caps} : Wide.Call C S → Bool | .pass x => hands x.ask | _ => false
theorem free_control : Free (Reductions.control R N C α) handsCall handsOp := by
  have up (z) : Law.Calls (onBelow handsOp) (asking (C := C) (S := S) z) 0 := calls_call _ le_rfl
  have tests (P st L x) : Law.Calls (onBelow handsOp) (tested (C := C) (S := S) P st L x) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (calls_call _ le_rfl) trivial)
  refine ⟨fun _ => trivial, fun x s hx => Law.calls_map.2 ?_, fun _ _ => trivial⟩
  cases x
  case pass x => cases x <;> first | exact (hx rfl).elim | exact calls_ite (Law.calls_map.2 (calls_call _ le_rfl)) trivial
  all_goals simp only [Wide.answer]
  case ora => exact Law.calls_map.2 (calls_call _ le_rfl)
  case b1 => exact calls_ite (Law.calls_map.2 (calls_call _ le_rfl)) trivial
  case b2 => split; exacts [calls_ite (Law.calls_map.2 (calls_call _ le_rfl)) trivial, trivial]
  case b3 =>
    split
    · refine calls_add (m := 0) (tests ..) fun y => ?_
      cases y
      · trivial
      · exact calls_add (m := 0) (up _) fun _ => calls_add (m := 0) (calls_streams up ..) fun _ => trivial
    · trivial
  case b4 =>
    split
    · split; exacts [Law.calls_map.2 (calls_call _ le_rfl), trivial]
    · trivial
  case bind => trivial
  case ready => trivial
  case w1 => split; exacts [calls_ite (Law.calls_map.2 (calls_digest up ..)) trivial, trivial]
  case steer =>
    split
    · refine calls_add (m := 0) (tests ..) fun y => ?_
      cases y; exacts [trivial, Law.calls_map.2 (calls_steer up ..)]
    · trivial
  all_goals split; exacts [Law.calls_map.2 (calls_call _ le_rfl), trivial]
attribute [local irreducible] Late.look in
theorem free_toHanded : Free (Reductions.toHanded R N C α) handsOp hands := by
  have looks (s : Late C S) (P st L) : Law.Calls (onBelow hands) (s.looks P st L) 0 := by
    unfold Late.looks; exact calls_each (n := 0) fun k => calls_ite (calls_looking C s _ _) trivial
  have opening (s : Late C S) (h x) : Law.Calls (onBelow hands) (s.opening h x) 0 := Law.calls_map.2 (calls_opens ..)
  have sum (U) (x : Up.Sums.Call) : Law.Calls (onBelow hands) (summed (C := C) (S := S) U x) 0 := calls_call _ le_rfl
  refine ⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun x s hx => Law.calls_map.2 ?_, fun _ _ => trivial⟩
  rcases x with (z | y) | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | _ | ⟨t, B⟩ | ⟨t, W, m⟩ | _ | _ | x
  all_goals simp only [imitating]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Law.calls_map.2 ?_
    unfold Commit.State.read; cases s.2.lots.place y.1 y.2
    exacts [trivial, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  · cases Option.filter _ (handle (C := C) (E := E) none r)
    exacts [trivial, Law.calls_map.2 (calls_lot ..)]
  · cases handle (C := C) (E := E) none r
    · trivial
    · refine calls_add (n := 0) (m := 0) (calls_ite ?_ (Law.calls_map.2 (calls_sample _))) fun _ => opening ..
      exact calls_add (m := 0) (looks ..) fun _ => calls_add (m := 0) (sum ..) fun _ _ _ => trivial
  · exact Law.calls_map.2 (calls_test _ (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) ..)
  · cases t.handle (C := C)
    exacts [trivial, Law.calls_map.2 (calls_lot ..)]
  · cases t.handle (C := C)
    · trivial
    · refine calls_add (n := 0) (m := 0) (calls_ite ?_ (calls_sample _)) fun _ => opening ..
      exact calls_add (m := 0) (looks ..) fun _ => calls_add (m := 0) (sum ..) fun _ => trivial
  · exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (sum ..)) (calls_sample _))
  · exact Law.calls_map.2 (calls_ite (fun _ _ => Law.calls_map.2 (sum ..)) fun _ _ _ _ => trivial)
  · exact Law.calls_map.2 (calls_call _ (Up.unmarked hx))
end

section
open Graupel.Proof.Whole (costs_call costs_map costs_then costs_ite costs_elim costs_each costs_via sided)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {β γ : Type}
abbrev Quiet (p : Mixed (E := E) T N C β) (n : ℕ) : Prop :=
  Whole.Costs (Sum.elim (Call.rate 0 0) fun y => (handsCall y).toNat) p n
theorem quiet_own {p : Code E β} {n} (h : Whole.Costs (Call.rate 0 0) p n) : Quiet (T := T) (N := N) (C := C) (own p) n :=
  costs_via (fun x => costs_call (Sum.inl x) le_rfl) h
theorem quiet_wide (y : Below (E := E) T N C) (h : handsCall y = false) : Quiet (wide y) 0 := costs_call _ (by simp [h])
theorem quiet_along {L : ByAttempt β} {f : Attempt → β → Mixed (E := E) T N C (Option γ)} (h : ∀ a v, Quiet (f a v) 0) :
    Quiet (along L f) (56 * 0) := costs_each fun _ => costs_elim costs_pure (h _)
theorem quiet_thin (s : State E) (u : Numbers) (r x) : Quiet (T := T) (N := N) (C := C) (thin F s u r x) 0 := by
  unfold thin
  dsimp only
  repeat' first
    | with_reducible exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact quiet_wide _ rfl
         | exact quiet_along fun _ _ => quiet_wide _ rfl
         | exact quiet_along fun _ _ => costs_map (quiet_wide _ rfl)
         | exact quiet_own (costs_hash _)
         | exact quiet_own (costs_digest ..)
         | exact quiet_own (costs_streams ..)
         | exact quiet_own (costs_name ..)
         | exact quiet_own (costs_gated ..)
       · omega
       try intro _)
    | split
theorem free_silent : Free (silent F T N C) (fun _ => false) handsCall := by
  have relay (z : Oracle) : Law.Calls (onBelow handsCall) (relay (E := E) T N C z) 0 := by
    cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
  refine ⟨fun _ => calls_add (m := 0) (relay _) fun _ => calls_add (m := 0) (relay _) fun _ => calls_add (m := 0) (relay _)
    fun _ _ _ => trivial, fun x s _ => ?_, fun _ _ => trivial⟩
  cases x with
  | oracle z => exact Law.calls_map.2 (relay z)
  | step i run x =>
    refine Whole.Costs.calls (w := sided (fun y => (handsCall y).toNat) 0) ?_ (by rintro (_ | _) <;> exact le_rfl)
    refine costs_ite (fun _ => costs_map (costs_elim costs_pure fun _ => costs_via ?_ (quiet_thin ..))) costs_pure
    rintro ((z | x | ⟨j, x⟩) | y)
    · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
    · exact costs_pure
    · exact costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    · exact costs_call _ le_rfl
  | corrupt _ => trivial
  | ideal _ x => exact x.elim
end
theorem resharing_eq {E : Two.Sign.Engine} {S : Two.Up.Setup E} : resharing (S := S) = onBelow hands := by
  funext x; rcases x with (_ | _ | _ | _) | _ <;> rfl
theorem avoids : Avoids := fun E F T N C A _ _ _ i => by
  have a : Free (toWide F T N C) (onBelow fun _ => false) (onBelow handsCall) := by
    refine free_silent.passing fun _ _ => ?_; exact ⟨le_rfl, fun _ => trivial⟩
  have b : Free (control F T N C) (onBelow handsCall) (onBelow handsOp) := by
    refine (free_control ..).passing fun _ _ => ?_; trivial
  have c : Free (toHanded F T N C) (onBelow handsOp) (onBelow hands) := by
    refine (free_toHanded ..).passing fun _ _ => ?_; trivial
  rw [resharing_eq]
  exact c.run (b.run (a.run fun i => Whole.calls_unmarked (by rintro (_ | _) <;> exact Bool.false_ne_true) (A i))) i
end Graupel.Tamper
