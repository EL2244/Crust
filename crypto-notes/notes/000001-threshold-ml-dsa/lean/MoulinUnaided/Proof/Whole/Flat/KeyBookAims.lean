import Moulin.Proof.Majority.Roster.FlatBookAims
import MoulinUnaided.Proof.Whole.Flat.KeyBookBase
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys Bits Pledge number opening piece)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell Telling pledges opens look)
open MoulinUnaided.Engine.Shared.Sides (heads act retask Wider Starts Replies Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.KeyStore (Source)
open MoulinUnaided.Whole.Parts (rules)
open Moulin.Engine (nearAll)

section
variable {E : Moulin.Engine.Setup} (y : Moulin.Engine.Task E) (n : ℕ)
theorem at_back : (y.at n).back = y := by rcases y with ⟨_ | _ | _⟩ <;> simp [Task.at, Task.back]
theorem back_old : y.back.old = y.old := by rcases y with ⟨_ | _ | _⟩ <;> rfl
theorem back_to : y.back.to = y.to := by rcases y with ⟨_ | _ | _⟩ <;> rfl
theorem at_old : (y.at n).old = y.old := by rcases y with ⟨_ | _ | _⟩ <;> rfl
theorem at_to : (y.at n).to = y.to := by rcases y with ⟨_ | _ | _⟩ <;> rfl
theorem renum_nearAll (l : List (Common E)) : nearAll (renum y n) l = nearAll y l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [nearAll, ih, List.cons.injEq, and_true]
    rcases l.length with _ | _ | _ | _ | _ <;> simp only [Common.near, renum_new]
theorem near_task (d : Digest E) : d.near.1 = d.1 := by
  rcases d with ⟨⟨_ | _ | _⟩, _⟩ <;> rfl
theorem renum_near (l : List (Common E)) : Digest.near (renum y n, l) = (renum y n, (Digest.near (y, l)).2) := by
  have := renum_nearAll y n l
  rcases y with ⟨_ | _ | _⟩
  exacts [rfl, rfl, congrArg (Prod.mk _) this]
theorem under_task (d : Digest E) (e : Echo) : (d.under e).1 = d.1 := by
  unfold Digest.under; split_ifs; exacts [near_task d, rfl]
theorem renum_under (l : List (Common E)) (e : Echo) : Digest.under (renum y n, l) e = (renum y n, (Digest.under (y, l) e).2) := by
  unfold Digest.under; split_ifs; exacts [renum_near y n l, rfl]
theorem held_task (d : Digest E) (j) : (d.held j).1 = d.1 := by
  unfold Digest.held; split_ifs; exacts [rfl, near_task d]
theorem renum_held (l : List (Common E)) (j) : Digest.held (renum y n, l) j = (renum y n, (Digest.held (y, l) j).2) := by
  simp only [Digest.held, renum_old]; split_ifs; exacts [rfl, renum_near y n l]
theorem renum_pieces (e : Echo) : e.pieces (renum y n) = e.pieces y := by
  cases e <;> simp only [Echo.pieces, renum_old, renum_new]
end

variable {G : Box.Setup} {l : Places} {x : Lanes} {m : Marks G} {u : Made} {v : Bool → Made}
theorem timed_back (y : Moulin.Engine.Task (eng G)) : (timed u y).back = y := at_back ..
theorem aim_renum (y : Moulin.Engine.Task (eng G)) : ∃ n, (aim m x y).2 = renum y n := by
  rcases y with ⟨_ | _ | _⟩
  exacts [⟨0, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
theorem aim_inj {y y' : Moulin.Engine.Task (eng G)} (h : m.Holds y) (h' : m.Holds y') (e : aim m x y = aim m x y') : y = y' := by
  rcases y with ⟨_ | _ | _⟩ <;> rcases y' with ⟨_ | _ | _⟩ <;> simp only [aim, Prod.mk.injEq, Task.mk.injEq, reduceCtorEq, and_false,
    Kind.make.injEq, Kind.batch.injEq, Kind.hand.injEq] at e ⊢
  · exact e.2
  · exact ⟨e.2.1, e.2.2.1, Marks.number_inj h h' e.1 e.2.2.2.1, e.2.2.2.2⟩
  · exact ⟨e.2.1, e.2.2.1, Marks.number_inj h h' e.1 e.2.2.2.1, e.2.2.2.2⟩
theorem renames : Renames (aims l x m u v) := by
  refine ⟨fun y a h => ?_, fun y y' a h h' => ?_⟩
  · rw [(aims_iff.1 h).2]
    rcases y with ⟨_ | _ | _⟩
    exacts [⟨0, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  · obtain ⟨h1, rfl⟩ := aims_iff.1 h
    obtain ⟨h2, e⟩ := aims_iff.1 h'
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (·.2.back) e
    simp only [timed_back] at e1 e2
    rw [h1.2, h2.2, aim_inj h1.1.1 h2.1.1 (Prod.ext e1 e2)]
theorem aims_timed {y : Moulin.Engine.Task (eng G)} (h : Admitted l x m y) :
    aims l x m u v (timed u y) = some ((aim m x y).1, timed (v (aim m x y).1) (aim m x y).2) :=
  aims_iff.2 (by rw [timed_back]; exact ⟨⟨h, rfl⟩, rfl⟩)
theorem lay_renum (nb : ℕ) (y n) : (rules G nb).lay (renum y n) = (rules G nb).lay y := by rcases y with ⟨_ | _ | _⟩ <;> rfl
theorem timed_append {y : Moulin.Engine.Task (eng G)} (a) (h : ∀ P home no K, y = ⟨.batch P home no K⟩ → (recOf no).run < u.length)
    (h' : ∀ P home no ρ, y = ⟨.hand P home no ρ⟩ → (recOf no).run < u.length) : timed (u ++ [a]) y = timed u y := by
  rcases y with ⟨_ | _ | _⟩
  · rfl
  · simp only [timed, List.getElem?_append_left (h _ _ _ _ rfl)]
  · simp only [timed, List.getElem?_append_left (h' _ _ _ _ rfl)]
theorem aims_hold : Aims := fun G l x m u v => by
  refine ⟨renames, fun hu hv s t a b y hy => ?_, lay_renum⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hy
  obtain ⟨⟨⟨h, early⟩, e₀⟩, rfl⟩ := aims_iff.1 hc
  obtain ⟨g, e⟩ := m.pass_gates s t
  generalize y.back = k at h early e₀ hc
  have side {no : ℕ} (hn : (recOf no).run < m.gates.length) : (recOf (m.number no)).run < (v (m.gs.side (recOf no).run)).length := by
    rw [recOf_number, hv]; exact Gates.pick_lt (Gates.pick_side hn)
  have key : (m.pass s t).Holds k ∧ aim (m.pass s t) x k = aim m x k ∧ timed (u ++ [a]) k = timed u k ∧
      timed (v (aim m x k).1 ++ [b]) (aim m x k).2 = timed (v (aim m x k).1) (aim m x k).2 := by
    rcases k with ⟨_ | _ | _⟩
    · exact ⟨trivial, rfl, rfl, rfl⟩
    all_goals
      refine ⟨⟨h.1, by rw [e, List.length_append]; exact h.2.trans_le (Nat.le_add_right ..)⟩, ?_,
        timed_append a (by rintro _ _ _ _ ⟨⟩ <;> exact hu ▸ h.2) (by rintro _ _ _ _ ⟨⟩ <;> exact hu ▸ h.2),
        timed_append b (by rintro _ _ _ _ ⟨⟩ <;> exact side h.2) (by rintro _ _ _ _ ⟨⟩ <;> exact side h.2)⟩
      simp only [aim, Marks.longer e h.2]
  subst e₀
  refine ⟨?_, key.2.1⟩
  rw [hc, ← key.2.2.1, aims_timed ⟨key.1, early⟩, key.2.1]
  by_cases q : (aim m x k).1 = s
  · subst q; rw [update_self, key.2.2.2]
  · rw [update_of_ne q]
end MoulinUnaided.Whole.Marking.Spot.Kinds
