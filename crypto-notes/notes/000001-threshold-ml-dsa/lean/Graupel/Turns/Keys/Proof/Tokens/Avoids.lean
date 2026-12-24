import Graupel.Proof.IdealKeygen.Known
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.MoreCount
import Graupel.Turns.Whole.Proof.Through
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the layers send no step of resharing and no list -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common Common.Threshold
open Graupel.Proof.Up (calls_digest calls_steer calls_streams calls_lot calls_opens calls_test handle)
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask)
open Graupel.Tamper (Free)
namespace Avoids
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Tokens.Links S) (C : Sign.Caps) (α : Type)
/-- The steps of resharing and the lists, at each of the three interfaces. -/
def hands : Ask S → Bool | .hand _ | .list .. => true | _ => false
def handsOp {C : Sign.Caps} : Tokens.Op C S → Bool | .pass x => hands x.ask | _ => false
def handsCall {C : Sign.Caps} : Tokens.Call C S → Bool | .pass x => hands x.ask | _ => false
theorem free_control : Free (Tokens.control R N C α) handsCall handsOp := by
  have up (z) : Law.Calls (onBelow handsOp) (Tokens.asking (C := C) (S := S) z) 0 := calls_call _ le_rfl
  have tests (P st L x) : Law.Calls (onBelow handsOp) (Tokens.tested (C := C) (S := S) P st L x) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (calls_call _ le_rfl) trivial)
  refine ⟨fun _ => trivial, fun x s hx => Law.calls_map.2 ?_, fun _ _ => trivial⟩
  cases x
  case pass x => cases x <;> first | exact (hx rfl).elim | exact calls_ite (Law.calls_map.2 (calls_call _ le_rfl)) trivial
  all_goals simp only [Tokens.answer]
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
attribute [local irreducible] Tokens.Late.look in
theorem free_toHanded : Free (Tokens.toHanded R N C α) handsOp hands := by
  have looks (s : Tokens.Late C S) (P st L) : Law.Calls (onBelow hands) (s.looks P st L) 0 := by
    unfold Tokens.Late.looks; exact calls_each (n := 0) fun k => calls_ite (Tokens.calls_looking C s _ _) trivial
  have opening (s : Tokens.Late C S) (h x) : Law.Calls (onBelow hands) (s.opening h x) 0 := Law.calls_map.2 (calls_opens ..)
  have sum (U) (x : Up.Tokens.Sums.Call) : Law.Calls (onBelow hands) (Tokens.summed (C := C) (S := S) U x) 0 := calls_call _ le_rfl
  refine ⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun x s hx => Law.calls_map.2 ?_, fun _ _ => trivial⟩
  rcases x with (z | y) | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | _ | ⟨t, B⟩ | ⟨t, W, m⟩ | _ | _ | _ | x
  all_goals simp only [Tokens.imitating]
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
  · exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (sum ..)) (calls_sample _))
  · exact calls_add (n := 0) (m := 0) (calls_ite (sum ..) (Law.calls_map.2 (calls_call _ le_rfl))) fun _ =>
      calls_ite (Law.calls_map.2 (calls_ite (Law.calls_map.2 (sum ..)) (calls_sample _))) trivial
  · exact Law.calls_map.2 (calls_call _ (Up.unmarked hx))
theorem profile_guard : (Whole.Pass.guard R).Profile Ask.isOra Ask.isOra id := by
  rintro (_ | ⟨z | _ | _ | _ | _ | _ | _, r, n⟩ | _ | _ | _) s hx <;> try cases hx
  exact ⟨Whole.Pass.ask (.sum (.ora z) r n), rfl, fun _ => weigh_below rfl le_rfl⟩
theorem free_guard : Free (Whole.Pass.guard R) hands hands := by
  have up (z) : Law.Calls (onBelow hands) (Whole.Pass.top (S := S) z) 0 := calls_call _ le_rfl
  refine ⟨fun _ => trivial, fun x s hx => Law.calls_map.2 ?_, fun _ _ => trivial⟩
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, n⟩ | q | ⟨p, ρ⟩ | _
  case hand => exact (hx rfl).elim
  case list => exact (hx rfl).elim
  case sum.more =>
    refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun y => ?_
    cases y
    exacts [trivial, calls_add (n := 0) (m := 0) (up _) fun _ => Law.calls_map.2 (calls_streams up ..)]
  case sum.moment =>
    refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun y => ?_
    split
    exacts [calls_add (n := 0) (m := 0) (calls_digest up ..) fun _ => Law.calls_map.2 (calls_steer up ..), trivial]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem resharing_eq {D₀ : Type} : resharing (S := S) (D₀ := D₀) = onBelow (onBelow hands) := by
  funext x; rcases x with ((_ | _ | _ | _ | _) | _) | _ <;> rfl
end

section
open Graupel.Proof.Whole (costs_call costs_map costs_then costs_ite costs_elim costs_each costs_via sided)
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {C : Finset Party} {β γ : Type}
abbrev Quiet (p : Whole.Mixed (E := E) Z C β) (n : ℕ) : Prop :=
  Proof.Whole.Costs (Sum.elim (Whole.callRate 0 0) fun y => (handsCall y).toNat) p n
theorem quiet_own {p : Whole.Code E β} {n} (h : Proof.Whole.Costs (Whole.callRate 0 0) p n) : Quiet (Z := Z) (C := C) (Whole.own p) n :=
  costs_via (fun x => costs_call (Sum.inl x) le_rfl) h
theorem quiet_wide (y : Whole.Below (E := E) Z C) (h : handsCall y = false) : Quiet (Whole.wide y) 0 := costs_call _ (by simp [h])
theorem quiet_along {L : ByAttempt β} {f : Attempt → β → Whole.Mixed (E := E) Z C (Option γ)} (h : ∀ a v, Quiet (f a v) 0) :
    Quiet (Whole.along L f) (56 * 0) := costs_each fun _ => costs_elim costs_pure (h _)
theorem quiet_thin (s : Whole.State E) (u : Numbers) (r x) : Quiet (Z := Z) (C := C) (Whole.thin F s u r x) 0 := by
  unfold Whole.thin
  dsimp only
  repeat' first
    | with_reducible exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | exact (quiet_own (Whole.costs_approvals ..)).mono (by omega)
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact quiet_wide _ rfl
         | exact quiet_along fun _ _ => quiet_wide _ rfl
         | exact quiet_along fun _ _ => costs_map (quiet_wide _ rfl)
         | exact quiet_own (Whole.costs_hash _)
         | exact quiet_own (Whole.costs_named _)
         | exact quiet_own (Whole.costs_digest ..)
         | exact quiet_own (Whole.costs_streams ..)
         | exact quiet_own (Whole.costs_name ..)
         | exact quiet_own (Whole.costs_maskKeys ..)
         | exact quiet_own (Whole.costs_gates ..)
         | exact quiet_own (Whole.costs_masks ..)
       · omega
       try intro _)
    | split
theorem free_silent : Free (silent F Z C) (fun _ => false) handsCall := by
  have relay (z : Whole.Oracle) : Law.Calls (onBelow handsCall) (Whole.relay (E := E) Z C z) 0 := by
    rcases z with z | z
    · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
  refine ⟨fun _ => calls_add (m := 0) (relay _) fun _ => calls_add (m := 0) (relay _) fun _ => calls_add (m := 0) (relay _)
    fun _ _ _ _ _ => trivial, fun x s _ => ?_, fun _ _ => trivial⟩
  cases x with
  | oracle z => exact Law.calls_map.2 (relay z)
  | step i run x =>
    refine Proof.Whole.Costs.calls (w := sided (fun y => (handsCall y).toNat) 0) ?_ (by rintro (_ | _) <;> exact le_rfl)
    refine costs_ite (fun _ => costs_map (costs_elim costs_pure fun _ => costs_via ?_ (quiet_thin ..))) costs_pure
    rintro (((z | x | ⟨j, x⟩) | (q | x | ⟨j, x⟩ | ⟨j, x⟩)) | y)
    · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
    · exact costs_pure
    · exact costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact costs_pure
    · exact costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    · exact costs_ite (fun _ => costs_pure) (costs_map (costs_call _ le_rfl))
    · exact costs_call _ le_rfl
  | corrupt _ => trivial
  | ideal _ x => exact x.elim
end
end Avoids
open Avoids in
theorem avoids : Avoids := fun E F Z o C A _ _ i => by
  have a : Free (toWide F Z o C) (onBelow (onBelow fun _ => false)) (onBelow (onBelow handsCall)) := by
    unfold toWide; refine IdealKeygen.Free.relayed (ρ' := Halves) (free_silent.passing fun _ _ => ?_); exact ⟨le_rfl, fun _ => trivial⟩
  have b : Free (control F Z o C) (onBelow (onBelow handsCall)) (onBelow (onBelow handsOp)) := by
    unfold control both; refine IdealKeygen.Free.relayed ((free_control ..).passing fun _ _ => ?_); trivial
  have c : Free (toHanded F Z o C) (onBelow (onBelow handsOp)) (onBelow (onBelow hands)) := by
    unfold toHanded both; refine IdealKeygen.Free.relayed ((free_toHanded ..).passing fun _ _ => ?_); trivial
  have d : Free (guard E Z o C) (onBelow (onBelow hands)) (onBelow (onBelow hands)) := by
    refine IdealKeygen.Free.relayed ((free_guard _).passing fun _ _ => ?_); trivial
  rw [resharing_eq]
  exact d.run (c.run (b.run (a.run fun i => Proof.Whole.calls_unmarked
    (by rintro ((_ | _) | _) <;> exact Bool.false_ne_true) (A i)))) i
end Graupel.Turns.Keys.WithTokens
