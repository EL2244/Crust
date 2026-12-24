import Moulin.Proof.Majority.Last.GrantLowerBase
import Moulin.Proof.Majority.Last.GrantLowerEngine
import MoulinUnaided.Proof.Shared.GrantCountMiddleSim
import MoulinUnaided.Proof.Shared.GrantMiddle
import MoulinUnaided.Statement.EngineShared
open Moulin.Engine Moulin.Proof.Taken.Grant MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Name
open Classical Finset _root_.Common
open Moulin.Engine (Setup)
open Moulin.Engine
open Moulin.Proof.Taken.Grant (Path)
open MoulinUnaided.Whole.Committees.Grant.Engine (begun advanced back_seats)
open MoulinUnaided.Whole.Committees.Grant.Count (Booked same_four)
open Moulin.Proof.Last.Grant (Calm path_all)
variable {G : Setup} {F : Face G} {W α : Type}

def tasks (w : World G) : List (Moulin.Engine.Task G) := w.runs.map (·.dg.1.back)
variable {w : World G} (ρ : Rules G) {S : Moulin.Engine.Top F → Prop} {μ : Mode F}
theorem tasks_set {l : List (Run G)} {c : ℕ} {a₀ a : Run G} (e : l[c]? = some a₀) (task : a.dg.1 = a₀.dg.1) :
    (l.set c a).map (·.dg.1.back) = l.map (·.dg.1.back) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [List.map_set, task]
  have := List.set_getElem_self (as := l.map (·.dg.1.back)) (i := c) (by simpa using lt)
  rwa [List.getElem_map] at this
theorem tasks_settle (hd : ∀ x l, S (.draw x l)) {c a₀} (e : w.runs[c]? = some a₀) {a : Run G} (task : a.dg.1 = a₀.dg.1) (p) :
    Moulin.Proof.Taken.Grant.Path S (w.settle μ c a p) fun r => tasks r.2 = tasks w := by
  refine (advanced hd _ _).bind fun y _ => ?_
  rcases y with (_ | kept) | ⟨s, g⟩
  · exact tasks_set e (by exact task)
  · show tasks (Prod.snd (ite _ _ _)) = _
    split <;> exact tasks_set e (by exact task)
  · exact tasks_set e (by exact task)
theorem tasks_answer (s) (x : Move F) (hx : ∀ c v, x ≠ .pass c v) (outer : ∀ y, x = .base y → F.outer y → S (.base y))
    (draw : ∀ x l, S (.draw x l)) (coin : ∀ r v, Moulin.Proof.Taken.Grant.Path S (inTop F (F.box none (.toss r v))) fun _ => True) :
    Moulin.Proof.Taken.Grant.Path S (Moulin.Engine.answer ρ s μ x w) fun r => tasks w <+: tasks r.2 := by
  have drop {c : ℕ} {a} (e : w.runs[c]? = some a) : tasks w <+: tasks { w with runs := w.runs.set c { a with wait := none } } := by
    rw [tasks, tasks, tasks_set (a := { a with wait := none }) e rfl]
  cases x <;> simp only [Moulin.Engine.answer]
  case base y =>
    split
    exacts [.map ⟨outer y rfl ‹_›, fun _ => List.prefix_rfl⟩, List.prefix_rfl]
  case start j t =>
    split
    swap
    · exact List.prefix_rfl
    refine (advanced draw _ _).bind fun y _ => ?_
    cases y
    swap
    · exact List.prefix_rfl
    refine (tasks_settle draw List.getElem?_concat_length rfl _).mono (fun _ => id) fun _ e => e ▸ ?_
    exact (List.prefix_append ..).map _
  case audit c =>
    show tasks w <+: tasks (Prod.snd (Option.elim _ _ _))
    rcases e : w.runs[c]? with _ | a
    · exact List.prefix_rfl
    · simp only [Option.filter]
      split
      exacts [drop e, List.prefix_rfl]
  case coin e d =>
    split
    · split
      exacts [.map ((same_four coin d).mono (fun _ => id) fun _ ⟨_, e⟩ => e ▸ List.prefix_rfl), List.prefix_rfl]
    · exact List.prefix_rfl
  case pass c v => exact (hx c v rfl).elim
  case reply c r held off =>
    split
    swap
    · exact List.prefix_rfl
    next a e =>
    split
    swap
    · exact List.prefix_rfl
    split
    swap
    · exact drop e
    split
    · refine (same_four coin _).bind fun ⟨g, _⟩ ⟨_, e'⟩ => ?_
      cases e'
      exact (tasks_settle draw (by exact e) (by rfl) _).mono (fun _ => id) fun _ e => e ▸ List.prefix_rfl
    · exact (tasks_settle draw e (by rfl) _).mono (fun _ => id) fun _ e => e ▸ List.prefix_rfl
  case look => exact List.prefix_rfl

def Grown (l : List (Party G × Moulin.Engine.Task G)) (w w' : World G) : Prop :=
  tasks w <+: tasks w' ∧ ∀ m o, Booked Task.back w m o → Booked Task.back w' (l ++ m) o
theorem Grown.refl : Grown [] w w := ⟨List.prefix_rfl, fun _ _ => id⟩
theorem real_calm {S : F.Q → Prop} (wave : F.Q → List W) (s) (x : Move F) (hx : ∀ c v, x ≠ .pass c v)
    (outer : ∀ y, x = .base y → F.outer y → S y) (coin : ∀ r v, Moulin.Proof.Taken.Grant.Path S (F.box none (.toss r v)) fun _ => True) :
    Moulin.Proof.Taken.Grant.Path (Calm S) (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) x w) fun r =>
      Grown ((begun Task.back wave x).filterMap Sum.getRight?) w r.2 := by
  have four {T : F.Q → Prop} (coin : ∀ r v, Moulin.Proof.Taken.Grant.Path T (F.box none (.toss r v)) fun _ => True) (r v) :
      Moulin.Proof.Taken.Grant.Path (Calm T) (inTop F (F.box none (.toss r v))) fun _ => True :=
    (coin _ _).renamed (g := fun x => Coin.call (Top.base x)) fun _ e => ⟨e, fun _ => trivial⟩
  have plain (s) : Moulin.Proof.Taken.Grant.Path (Calm S) (Moulin.Engine.answer ρ s (Engine.Shared.real ρ) x w) fun r => Grown ((begun Task.back wave x).filterMap Sum.getRight?) w r.2 :=
    (path_all (H := fun i : _ × _ => Booked Task.back w i.1 i.2) (S' := fun _ => True)
      (tasks_answer ρ s x hx outer (fun _ _ => trivial) (four coin))
      fun i b => b.answer (fun t => (back_seats t).2) ρ s wave x hx (fun _ _ => trivial) (fun _ _ => trivial)
        (fun r v => (four coin r v).mono (fun _ _ => trivial) fun _ => id) fun _ _ _ _ => ⟨_, _, rfl⟩).mono (fun _ => id)
      fun r h => ⟨h.1, fun m o => h.2 (m, o)⟩
  cases x
  case coin =>
    simp only [Engine.Shared.answer]
    split
    exacts [.refl, plain _]
  case start => exact plain s
  all_goals exact plain noStr
end MoulinUnaided.Whole.Parts.Sizes.Name
