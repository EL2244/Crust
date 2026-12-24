import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.UpCountBase
import Graupel.Statement.Reductions.Caller
open Common.Hop Graupel.Proof.Sign Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Code Counts below calls_drawn calls_multipliers calls_serve calls_then steps_of unmarked)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (forging)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (Layer Gains Sends onBelow Nothing)
open Graupel.Proof.Sign (Top Caps Batch Positive)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Cell Rid)
variable {E : Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (α : Type)

theorem calls_calling {c : Sign.Call Sign.Top Batch ⊕ Empty → Bool} {d a w : ℕ} (up : ∀ z, Law.Calls c (below (E := E) (.ora z)) d)
    (sent : ∀ x : Sign.Call Sign.Top Batch, ¬ x.isOra → Law.Calls c (below (E := E) x) a) (room : a + 133 * d ≤ w) :
    (toSign R C H α).Steps Call.isOra c (fun _ => True) w := by
  refine steps_of (fun i => ?_) (fun x s hx => Law.calls_map.2 ?_) fun _ _ => trivial
  · exact calls_le (up _) (fun _ => calls_add (up _) fun _ => calls_add (m := 0) (up _) fun _ => trivial) (by omega)
  rcases x with e | ⟨x, r, off⟩ | ρ
  · trivial
  · refine Law.calls_map.2 (calls_serve _ (a := a) up (fun x => ?_) (fun x b => Law.calls_map.2 ?_) (fun h => ?_) (fun h l => ?_)
      (by omega) C _ _ x _ hx)
    · exact Law.calls_map.2 (sent _ Bool.false_ne_true)
    · simp only [calling]; split
      exacts [fun _ _ => Law.calls_map.2 (sent _ Bool.false_ne_true), trivial]
    · exact fun _ _ => trivial
    · simp only [keeping, calling]; split
      · have n : #(h.x.set \ R.bad h.y.2.1) * d ≤ 128 * d :=
          Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))
        refine calls_le (m := a + 128 * d) (calls_multipliers up ..) (fun _ => calls_drawn fun _ => calls_drawn fun _ => ?_) (by omega)
        refine calls_add (sent _ Bool.false_ne_true) fun _ => calls_drawn fun _ => ?_
        exact calls_le (m := 0) (calls_each fun _ => calls_ite trivial (up _)) (fun _ => trivial) n
      · trivial
  · exact calls_ite (Law.calls_map.2 (calls_sample _)) trivial
theorem sum_ora {Q Y : Type} {V : Q → Type} (s : State S Y) (T) (c : ℕ → (Party → S.Share) → Code V E Y) (z r f) :
    s.sum R C T c (.ora z) r f = (·, s) <$> (c r f).up z := by
  simp only [State.sum, Up.Code.serve, Up.Sums.Call.isOra, Bool.not_true, Bool.or_false, Functor.map_map]; rfl
theorem counts_sign : Counts (toSign R C H α) Call.isOra Sign.Call.isOra id 133 1 where
  some := ⟨(Classical.arbitrary _, State.start)⟩
  profile x s hx := by
    rcases x with _ | ⟨z | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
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
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩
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
theorem counts_held : Counts (toHeldWith R look) Ask.isOra Call.isOra id 3 1 where
  some := ⟨⟨Classical.arbitrary _, (R.targets.shared 0 0).2, fun _ => none⟩⟩
  profile x s hx := by
    rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    exact ⟨asked (.sum (.ora z) r _), rfl, fun _ => weigh_below rfl le_rfl⟩
  calls := calls_relaying R look (d := 1) (a := 0) (fun _ => Bool.false_ne_true) (fun _ _ => calls_one _)
    (fun x hx => calls_call _ (unmarked hx)) ⟨le_rfl, by decide⟩
  sends := calls_relaying R look (d := 0) (a := 1) (fun _ => Bool.false_ne_true)
    (fun x hx => calls_call _ (unmarked (b := !x.isOra) (by simp [hx]))) (fun _ _ => calls_one _) ⟨by decide, le_rfl⟩

theorem through : Through := fun C H _ _ R α _ M => ⟨fun _ b s => (counts_sign R C H α).gains s le_rfl b,
  fun _ look _ b s => ⟨(counts_held R look).gains s le_rfl b, one_mul (M + 2) ▸ (counts_held R look).sent s⟩⟩
theorem same : Same := fun _ _ => rfl
end Graupel.Proof.Two.Up.Held
