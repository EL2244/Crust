import Graupel.Proof.UpCountBase
import Graupel.Turns.Whole.Proof.HeldPlan
/-! The calls of the layers toHeldWith and toSign with tokens, counted. -/
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Counts calls_drawn calls_multipliers calls_then steps_of unmarked)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Common (Layer Gains Sends onBelow Nothing)
open Graupel.Proof.Sign (Top Caps Batch Positive)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Cell Rid)
variable {E : Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (α : Type)

theorem calls_serve {Q Y : Type} {V : Q → Type} {c : Q → Bool} {d a w : ℕ} (k : Code V E Y) (up : ∀ z, Law.Calls c (k.up z) d)
    (piece : ∀ x, Law.Calls c (k.piece x) a) (shown : ∀ x b, Law.Calls c (k.shown x b) a) (drawn : ∀ x, Law.Calls c (k.drawn x) 0)
    (told : ∀ h, Law.Calls c (k.told h) w) (closed : ∀ h l, Law.Calls c (k.closed h l) w)
    (tests : ∀ τ e x, Law.Calls c (k.tests τ e x) w) (responds : ∀ h z, Law.Calls c (k.responds h z) w)
    (room : a + 34 * d ≤ w) (C S T) (x : Up.Tokens.Sums.Call) (t : Tries Y) (hx : ¬ x.isOra) : Law.Calls c (k.serve C S T x t) w := by
  rcases x with z | x | x | τ | ⟨τ, l⟩ | ⟨τ, j, x⟩ | τ <;> simp only [Up.Tokens.Code.serve]
  · exact (hx rfl).elim
  · exact calls_ite (calls_le (piece x) (fun _ => calls_add (up _) fun _ => Law.calls_map.2 (Up.calls_streams up ..)) (by omega)) trivial
  · split
    · refine calls_ite (calls_le (m := 34 * d) (shown ..) (fun _ => calls_le (m := 34 * d) (drawn _) (fun _ => ?_) (by omega)) room) trivial
      split
      · trivial
      · exact calls_le (Up.calls_digest up ..) (fun _ => calls_add (m := 0) (Up.calls_steer up ..) fun _ => trivial) (by omega)
    · trivial
  · split
    exacts [Law.calls_map.2 (told _), trivial]
  · split
    exacts [Law.calls_map.2 (closed ..), trivial]
  · split
    exacts [calls_ite (calls_ite (Law.calls_map.2 (tests ..)) trivial) trivial, trivial]
  · split
    exacts [Law.calls_map.2 (responds ..), Law.calls_map.2 (responds ..), Law.calls_map.2 (responds ..), trivial]
theorem calls_calling {c : Sign.Tokens.Call ⊕ Empty → Bool} {d a w : ℕ} (up : ∀ z, Law.Calls c (below (E := E) (.ora z)) d)
    (sent : ∀ x : Sign.Tokens.Call, ¬ x.isOra → Law.Calls c (below (E := E) x) a) (room : a + 133 * d ≤ w) :
    (toSign R C H α).Steps Call.isOra c (fun _ => True) w := by
  refine steps_of (fun i => ?_) (fun x s hx => Law.calls_map.2 ?_) fun _ _ => trivial
  · exact calls_le (up _) (fun _ => calls_add (up _) fun _ => calls_add (m := 0) (up _) fun _ => trivial) (by omega)
  rcases x with e | ⟨x, r, off⟩ | ρ
  · trivial
  · refine Law.calls_map.2 (calls_serve _ (a := a) up (fun x => ?_) (fun x b => Law.calls_map.2 ?_) (fun x => ?_) (fun h => ?_)
      (fun h l => ?_) (fun τ e x => ?_) (fun h z => ?_) (by omega) C _ _ x _ hx)
    · exact Law.calls_map.2 (sent _ Bool.false_ne_true)
    · simp only [calling]; split
      exacts [fun _ _ => Law.calls_map.2 (sent _ Bool.false_ne_true), trivial]
    · exact calls_each (n := 0) fun _ => calls_ite (calls_sample _) trivial
    · exact fun _ _ => trivial
    · simp only [keeping, calling]; split
      · refine calls_le (m := a) (calls_multipliers up ..) (fun _ => calls_drawn fun _ => ?_) (by omega)
        exact calls_add (m := 0) (sent _ Bool.false_ne_true) fun _ => trivial
      · trivial
    · exact calls_then (sent _ Bool.false_ne_true) (by omega)
    · exact calls_ite trivial fun _ _ => trivial
  · exact calls_ite (Law.calls_map.2 (calls_sample _)) trivial
theorem sum_ora {Q Y : Type} {V : Q → Type} (s : State S Y) (T) (c : ℕ → (Party → S.Share) → Code V E Y) (z r f) :
    s.sum R C T c (.ora z) r f = (·, s) <$> (c r f).up z := by
  simp only [State.sum, Up.Tokens.Code.serve, Up.Tokens.Sums.Call.isOra, Bool.not_true, Bool.or_false, Functor.map_map]; rfl
theorem counts_sign : Counts (toSign R C H α) Call.isOra Sign.Tokens.Call.isOra id 133 1 where
  some := ⟨(Classical.arbitrary _, State.start)⟩
  profile x s hx := by
    rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
    refine ⟨below (.ora z), ?_, fun _ => weigh_below rfl le_rfl⟩
    simp only [toSign, serve, sum_ora, Functor.map_map]; rfl
  calls := calls_calling R C H α (d := 1) (a := 0) (fun _ => calls_one _) (fun x hx => calls_call _ (unmarked hx)) le_rfl
  sends := calls_calling R C H α (d := 0) (a := 1) (fun _ => calls_call _ le_rfl) (fun _ _ => calls_one _) le_rfl

theorem calls_bare {c : Call S ⊕ Cell 128 → Bool} (side : ∀ z, ¬ c (.inr z)) (q : Step S) (d : Disks S) :
    Law.Calls c (bare R q d) 0 := by
  have read (cell hidden known) : Law.Calls c (Offsets.streams (fun z => (call (Sum.inr z) : Under S _)) cell hidden known) 0 :=
    calls_each (n := 0) fun _ => calls_ite (calls_call _ (unmarked (side _))) trivial
  cases q <;> simp only [bare, Offsets.Setting.answer] <;> try trivial
  all_goals split <;> try trivial
  · exact calls_ite (calls_add (m := 0) (read ..) fun _ _ _ => trivial) trivial
  · exact calls_ite (calls_add (m := 0) (read ..) fun _ => trivial) trivial
variable {α} {β : Type} (look : Look S α β)
theorem calls_relaying {c : Call S ⊕ Cell 128 → Bool} {d a w : ℕ} (side : ∀ z, ¬ c (.inr z))
    (up : ∀ x : Call S, x.isOra → Law.Calls c (asked x) d) (sent : ∀ x : Call S, ¬ x.isOra → Law.Calls c (asked x) a)
    (room : 3 * d ≤ w ∧ a ≤ w) : (toHeldWith R look).Steps Ask.isOra c (fun _ => True) w := by
  refine steps_of (fun i => ?_) (fun x s hx => ?_) fun _ _ => trivial
  · exact calls_le (up _ rfl) (fun _ => calls_add (up _ rfl) fun _ => calls_add (m := 0) (up _ rfl) fun _ _ _ => trivial) (by omega)
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ | _
  · exact calls_then (sent _ Bool.false_ne_true) room.2
  · have one := calls_then (f := (·, s)) (sent (.sum x r (stored s.d r name)) hx) room.2
    cases x <;> first | exact one | exact calls_ite one trivial
  · exact calls_ite trivial (calls_then (calls_bare R side ..) w.zero_le)
  · refine calls_ite (calls_le (m := w) (calls_bare R side ..) ?_ (zero_add w).le) trivial
    rintro ⟨_ | ⟨k, i, v⟩, d⟩
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.y k
      exacts [calls_then (sent _ Bool.false_ne_true) room.2, trivial]
  · exact Law.calls_map.2 (calls_sample _)
theorem counts_held : Counts (toHeldWith R look) Ask.isOra Call.isOra id 3 1 where
  some := ⟨⟨Classical.arbitrary _, (R.targets.shared 0 0).2, fun _ => none⟩⟩
  profile x s hx := by
    rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, r, name⟩ | _ | _ | _ <;> try cases hx
    exact ⟨asked (.sum (.ora z) r _), rfl, fun _ => weigh_below rfl le_rfl⟩
  calls := calls_relaying R look (d := 1) (a := 0) (fun _ => Bool.false_ne_true) (fun _ _ => calls_one _)
    (fun x hx => calls_call _ (unmarked hx)) ⟨le_rfl, by decide⟩
  sends := calls_relaying R look (d := 0) (a := 1) (fun _ => Bool.false_ne_true)
    (fun x hx => calls_call _ (unmarked (b := !x.isOra) (by simp [hx]))) (fun _ _ => calls_one _) ⟨by decide, le_rfl⟩

theorem through : Through := fun C H _ _ R α _ M =>
  ⟨fun _ b s => ⟨(counts_sign R C H α).gains s le_rfl b, one_mul (M + 2) ▸ (counts_sign R C H α).sent s⟩,
  fun _ look _ b s => ⟨(counts_held R look).gains s le_rfl b, one_mul (M + 2) ▸ (counts_held R look).sent s⟩⟩
end Graupel.Proof.Two.Up.Tokens.Held
