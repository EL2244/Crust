import RobustTables.Proof.Joined.Game.Below
import RobustTables.Proof.Sworn.Follows

/-! # A move that is passed on keeps the invariant, and the simulator follows it -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Passing
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {a : All X} {s : J.Inside C} {u : J.Board × Set Item × Prop}

/-- A move that names points. -/
theorem tracks_name (h : Tracks u s) (y m n) {r} (e : r ∈ (fixed a (Firm.move C U.1 Q key (.name y m n) s.1.1)).support) :
    Tracks ({ u.1 with front := u.1.front.note u.2.1 (.name y m n) }, u.2) ((r.2, s.1.2), s.2) :=
  ⟨(Sworn.follows p X C U.1 Q key a _ s.1.1 _ h.1 r e).1 y m n rfl, h.2⟩
/-- Any other move. -/
theorem tracks_other (h : Tracks u s) {x : X.Move} (hx : ∀ y m n, x ≠ .name y m n) {r} (e : r ∈ (fixed a (Firm.move C U.1 Q key x s.1.1)).support) :
    Tracks (u.1, Ledger.seenBy u.2 x r.1) ((r.2, s.1.2), s.2) :=
  ⟨(Sworn.follows p X C U.1 Q key a _ s.1.1 _ h.1 r e).2 hx, h.2⟩
/-- The moves that are passed on as they are. -/
theorem plain_cases (x : X.Move) : (∃ j b K, x = .pass j b K) ∨ (∃ y m n, x = .name y m n) ∨
    (∀ s, Course.shownMoved J.R (Firm.move C U.1 Q key) x s = Firm.move C U.1 Q key x s) ∧ (∀ y m n, x ≠ .name y m n) ∧
      ∀ (u : J.Board × Set Item × Prop) r, followed (C := C) u (.inl x) r = (u.1, Ledger.seenBy u.2 x r) := by
  cases x with
  | pass j b K => exact .inl ⟨j, b, K, rfl⟩
  | name y m n => exact .inr (.inl ⟨y, m, n, rfl⟩)
  | _ => exact .inr (.inr ⟨fun _ => rfl, nofun, fun _ _ => rfl⟩)
end Passing
open Passing

theorem keepsMove_of (core : KeepsCore) : KeepsMove := fun p X J _ _ C U w Q ε key a x s K fine kept trim r hr => by
  have step (y : X.Move) := (core p X J C U w Q ε key a.low fine).2 y s K s.1.2.2 kept
  rw [below_move] at hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases plain_cases (J := J) (C := C) (U := U) (Q := Q) (key := key) x with ⟨j, b, K', rfl⟩ | ⟨y, m, n, rfl⟩ | ⟨e, hx, f⟩
  · obtain rfl : v = ((), s.1.1) := Pairs.mem_pure.1 hv
    exact ⟨kept, fun _ _ h => ⟨h, fun _ _ => rfl⟩, fun _ h => h⟩
  · obtain ⟨b, c⟩ := step (.name y m n) trim v hv
    exact ⟨b, c, fun u h => tracks_name (U := U) (Q := Q) (key := key) h _ _ _ hv⟩
  · rw [e] at hv
    obtain ⟨b, c⟩ := step x (fun y m n h => (hx y m n h).elim) v hv
    exact ⟨b, c, fun u h => f u _ ▸ tracks_other h hx hv⟩

end RobustTables.Knitting
