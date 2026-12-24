import RobustTables.Proof.Both.Below
import RobustTables.Proof.Sworn.Blind
import RobustTables.Proof.Run.Count

/-! # Calls that stay read pads in one way, and no ideal signature -/
noncomputable section
namespace RobustTables.Both
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Blinding
open RobustTables.Sworn.Blinding (fixed_fold)

/-- The functions that the routed code reads. -/
def routes (g : Fns J C) : Under J C
  | .inl (.inl (.inl (.inr (.pads l)))) => fun e => more g (.pad l e (keysIn g e))
  | .inl (.inl (.inr (.inl (.known l)))) => fun e => more g (.pad l e (keysIn g e))
  | z => mid g z
theorem fixed_keyed (g : Fns J C) (l : Label p) : fixed g (keyed l) = .pure fun e => more g (.pad l e (keysIn g e)) := by
  rw [keyed, Pairs.fixed_seq (a := keysIn g) rfl]
  refine (fixed_fold g (f := fun e => extra (.inl (.pad l e (keysIn g e)))) (fun _ => rfl) _ _).trans (congrArg PMF.pure (funext fun e => ?_))
  exact if_pos (by simp)
theorem fixed_routed {β : Type} (g : Fns J C) (c : J.R.Below C (Course.Oracle X) Course.Oracle.Val β) : fixed g (Joint.routed c) = fixed (routes g) c := by
  refine fixed_via g _ _ (fun z => ?_) c
  rcases z with (((z | z | l | z | z) | (z | z | z | l) | z) | z) | z
  case inl.inl.inl.inr.pads => exact fixed_keyed g l
  case inl.inl.inr.inl.known => exact fixed_keyed g l
  all_goals rfl
theorem routes_base (g : Fns J C) (z) (hz : ¬ IsPad z) : (routes g).low z = low g z := by
  rcases z with ((z | z | l | z | z) | (z | z | z | l) | z) | z
  case inl.inl.inr.pads => exact (hz ⟨l, .inl rfl⟩).elim
  case inl.inr.inl.known => exact (hz ⟨l, .inr rfl⟩).elim
  all_goals rfl
theorem routes_links (g : Fns J C) : (routes g).links = (mid g).links := rfl
theorem routes_pad {g g' : Fns J C} (h : Linked g g') (l : Label p) :
    After.pad C (wiresOf (routes g).low) (latesOf (routes g).low) l = After.pad C (wiresOf (low g')) (latesOf (low g')) l := funext fun e => by
  refine (ite_self (more g (.pad l e (keysIn g e)))).trans ?_
  rw [h.pad, if_pos (congrFun h.keys e)]

/-- Code that makes no marked call runs alike under two hosts that agree on all other calls. -/
theorem lawWith_off {Z σ α : Type} {V : Z → Type} {H H' : (z : Z) → σ → PMF (V z × σ)} {o : Z → Bool} (h : ∀ z, o z = false → H z = H' z)
    {c : Prog Z V α} (hc : c.Calls o 0) (s : σ) : lawWith H c s = lawWith H' c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (hc b) s)
  | ask z k ih =>
    have e : o z = false := by have := hc.1; revert this; cases o z <;> simp
    rw [lawWith, lawWith, h z e]
    refine congrArg _ (funext fun r => ih r.1 ?_ r.2)
    have := hc.2 r.1
    rwa [Nat.zero_sub] at this
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)
/-- A step of a run reads the functions of the run alone. -/
theorem turned_links {a a' : Under J C} (h : a.links = a'.links) (x : J.R.Turn C) (s : J.Inside C) : turned U w key a x s = turned U w key a' x s := by
  rw [turned, turned, Pairs.fixed_serve, Pairs.fixed_serve]
  refine lawWith_off (o := fun | .inl (.inl _) => true | _ => false) ?_
    (Run.Note.calls_running _ _ _ (fun _ => rfl) (fun _ => rfl) x (by cases x <;> simp [Run.Note.Covers])) _
  rintro ((z | z) | c | y) e
  · cases e
  · exact funext fun u => congrArg (fun v => PMF.pure (v, u)) (congrFun h z)
  · rfl
  · funext u
    simp only [tools, Course.trueTools]
    rw [fixed_via a _ (fun z => a.links (.inr z)) fun _ => rfl, fixed_via a' _ (fun z => a'.links (.inr z)) fun _ => rfl, h]
/-- A move that stays is played as a move that stays, or not at all. -/
theorem moved_stays (R : X.Course) (x : X.Move) (hx : ¬ Ledger.Gone x) : (∃ j b K, x = .pass j b K) ∨ ∃ (y : X.Move) (f : y.Reply → x.Reply), ¬ Ledger.Gone y ∧
    ∀ (play : (x : X.Move) → X.State → X.Whole (x.Reply × X.State)) (s : X.State), Course.moved R play x s = (fun r => (f r.1, r.2)) <$> play y s := by
  have same (y : X.Move) (m : X.Whole (y.Reply × X.State)) : m = (fun r => (id r.1, r.2)) <$> m := (id_map m).symm
  cases x with
  | pass j b K => exact .inl ⟨j, b, K, rfl⟩
  | name y m n =>
    rcases y with _ | _ | _ | _
    case some.attempt a => exact .inr ⟨.name (some (.attempt a)) { m with slot := R.slotOf a } n, id, id, fun _ _ => same _ _⟩
    all_goals exact .inr ⟨_, id, hx, fun _ _ => same _ _⟩
  | late x =>
    cases x with
    | call x n =>
      cases x with
      | nonce a k => exact .inr ⟨.late (.call (.nonce a k) n), fun r => (r.1.map fun _ => 0, r.2), hx, fun _ _ => rfl⟩
      | _ => exact .inr ⟨_, id, hx, fun _ _ => same _ _⟩
    | _ => exact .inr ⟨_, id, hx, fun _ _ => same _ _⟩
  | _ => exact .inr ⟨_, id, hx, fun _ _ => same _ _⟩
end Blinding
open Blinding

theorem blind : Blind := fun p X J _ _ C U w Q key g g' x s h hx => by
  rw [inside_eq, fixed_routed]
  rcases x with x | x
  · rw [below_move, below_move, PMF.map_comp]
    rcases moved_stays J.R x (hx x rfl) with ⟨j, b, K, rfl⟩ | ⟨y, f, hy, e⟩
    · show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
      rw [PMF.pure_map, PMF.pure_map]
      rfl
    · rw [e, e, fixed_map, fixed_map, (Sworn.Blinding.even_move (fun z hz => (routes_base g z hz).trans (h.base z hz)) (routes_pad h) y hy _).eq,
        show (wiped s).1.1 = unsign s.1.1 from rfl, Sworn.Blinding.move_unsign U.1 Q key y hy, fixed_map]
      simp only [PMF.map_comp]
      rfl
  · rw [below_turn, below_turn, PMF.map_comp, turned_links U w key ((routes_links g).trans h.links)]
    refine congrArg₂ PMF.map (funext ?_) rfl
    rintro ⟨⟨r, T, _ | y⟩, u⟩ <;> rfl

end RobustTables.Both
