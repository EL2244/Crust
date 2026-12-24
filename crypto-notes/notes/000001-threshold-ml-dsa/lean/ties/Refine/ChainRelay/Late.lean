import Refine.ChainRelay.Main
import Refine.ChainRelay.Proof.Late
/-! # Callers that take the actions when they choose

The claims on runs speak of calls that are each followed by take. The crate's actor takes once for each pass of its
loop, so a tick and other calls may come between two takes. Here take is a move of its own. The actor also calls wake
and stored, which only read. Moves carry no time for a take, so the claims on times stay claims on the times of the
calls. That an action leaves in the pass of its call is read from the actor. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay

/-- The moves in turn: a call, or take (none). The result holds the relay and all actions that were taken. -/
def drive [Ext] {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) :
    List (Option Call) → core.Relay L H → Result (core.Relay L H × List core.Action)
  | [], r => .ok (r, [])
  | some c :: rest, r => do
    let r ← c.make LI HI r
    drive LI HI rest r
  | none :: rest, r => do
    let (out, r) ← core.Relay.take LI HI r
    let (r, more) ← drive LI HI rest r
    .ok (r, out.val ++ more)

/-- From the state s on, fewer than 2^60 actions wait to be taken at each move. -/
def Roomy (C : Spec.Conf) : List (Option Call) → Spec.State → Prop
  | [], _ => True
  | some c :: rest, s => s.actions.length < 2 ^ 60 ∧ Roomy C rest (Spec.step C s c.event)
  | none :: rest, s => s.actions.length < 2 ^ 60 ∧ Roomy C rest { s with actions := [] }

/-- **Takes at any time.** Each list of moves returns on a new relay. The actions that were taken, followed by those that
still wait, are the actions of the same calls with take after each, and the states differ in the waiting actions alone.
So Runs, Queues, Origin, Draws and Mixes speak of these actions and this state. After a last take none waits. -/
def Late : Prop :=
  ∀ [Ext], Within → ∀ {L H : Type} (LI : layout.Layout L) (HI : ext.Hash H) (C : Spec.Conf) (moves : List (Option Call)),
    (∀ c ∈ moves.reduceOption, c.event.Small) → Roomy C moves (Spec.start C) →
    ∀ settings l epoch n me payload seed, Fixed LI HI C settings l epoch n me payload seed →
    (do let r ← core.Relay.new LI HI settings l epoch n me payload seed; drive LI HI moves r) ⦃ x =>
      let s := toState C x.1
      let out := x.2.map toAction ++ s.actions
      Plays LI HI C moves.reduceOption { s with actions := [] } out ∧
        Spec.Holds C (moves.reduceOption.map (·.event)) { s with actions := [] } out ∧
        (moves.getLast? = some none → s.actions = []) ⦄

section
variable [Ext] {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf}

theorem drive_spec (w : Within) : ∀ (moves : List (Option Call)) {r s} (out : List Spec.Action), Rep LI HI C r s →
    Spec.Inv C s → (∀ c ∈ moves.reduceOption, c.event.Small) → Roomy C moves s →
    drive LI HI moves r ⦃ x => (moves.reduceOption.map (·.event)).foldl (fun (x : Spec.State × List Spec.Action) e =>
      ({ Spec.step C x.1 e with actions := [] }, x.2 ++ (Spec.step C x.1 e).actions))
      ({ s with actions := [] }, out ++ s.actions) =
        ({ toState C x.1 with actions := [] }, out ++ x.2.map toAction ++ (toState C x.1).actions) ∧
      (moves = [] ∧ s.actions = [] ∨ moves.getLast? = some none → (toState C x.1).actions = []) ⦄
  | [], _, _, _, h, _, _, _ => (spec_ok _).2 (by simp [h.state, List.reduceOption])
  | none :: rest, r, s, out, h, inv, small, room => by
    refine spec_bind (take_spec h) fun ⟨acts, r₁⟩ ⟨e, h₁⟩ => ?_
    refine spec_bind (drive_spec w rest (out ++ s.actions) h₁ (inv.actions []) small room.2) fun ⟨r₂, more⟩ ⟨e₂, last⟩ => ?_
    refine (spec_ok _).2 ⟨?_, fun end' => last (by cases rest <;> simp_all [List.getLast?_cons_cons])⟩
    rw [List.map_append, e, ← List.append_assoc]
    simpa [List.reduceOption] using e₂
  | some c :: rest, r, s, out, h, inv, small, room => by
    have hc := small c List.mem_cons_self
    obtain ⟨-, counts, -, -, calls⟩ := (calls_hold w).2 r s h inv room.1
    have made : c.make LI HI r ⦃ x => Rep LI HI C x (Spec.step C s c.event) ⦄ := by
      cases c with
      | broadcast now m => exact spec_bind ((calls now).2.2 m hc).1 fun x hx => (spec_ok _).2 hx.2
      | vote now p m => exact (((calls now).2.2 m hc.2).2 p).1
      | receive now p m => exact (((calls now).2.2 m hc.2).2 p).2.1
      | unplayed now p m => exact (((calls now).2.2 m hc.2).2 p).2.2
      | block now p b => exact (calls now).2.1 p b
      | tick now => exact (calls now).1
      | counts => exact spec_bind counts fun x hx => (spec_ok _).2 hx.2
    refine spec_bind made fun r₁ h₁ => spec_mono (drive_spec w rest out h₁ (inv.step h.fixed.fits hc)
      (fun d hd => small d (List.mem_cons_of_mem _ hd)) room.2) fun x ⟨e, last⟩ => ⟨?_, fun end' => last (by
      cases rest <;> simp_all [List.getLast?_cons_cons])⟩
    have same : Spec.step C s c.event = Spec.pre s.actions (Spec.step C { s with actions := [] } c.event) := by
      rw [← Spec.step_pre, Spec.pre, List.append_nil]
    rw [show (some c :: rest).reduceOption = c :: rest.reduceOption from rfl, List.map_cons, List.foldl_cons, ← e, same]
    simp only [Spec.pre, List.append_assoc]
end

theorem late : Late := fun w _ _ LI HI C moves small room settings l epoch n me payload seed fixed => by
  obtain ⟨r₀, e₀, h₀⟩ := spec_imp_exists (new_spec fixed)
  have run := runs w LI HI C _ small _ _ _ _ _ _ _ fixed
  simp only [e₀, bind_tc_ok] at run ⊢
  obtain ⟨⟨r, acts⟩, e₁, rep, out, -⟩ := spec_imp_exists run
  refine spec_mono (drive_spec w moves [] h₀ (Spec.inv_start fixed.fits) small room) fun x ⟨e, last⟩ => ?_
  have e : Spec.run C (moves.reduceOption.map (·.event)) =
    ({ toState C x.1 with actions := [] }, x.2.map toAction ++ (toState C x.1).actions) := e
  have plays : Plays LI HI C moves.reduceOption { toState C x.1 with actions := [] }
      (x.2.map toAction ++ (toState C x.1).actions) := by
    rw [e] at rep out
    exact ⟨_, _, _, _, _, _, _, r₀, r, acts, fixed, e₀, e₁, rep, out.symm⟩
  exact ⟨plays, (plays.holds w small).2, fun h => last (.inr h)⟩

end Refine.ChainRelay
