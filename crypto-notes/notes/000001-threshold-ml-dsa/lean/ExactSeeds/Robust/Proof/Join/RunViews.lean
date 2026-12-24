import ExactSeeds.Robust.Proof.Join.RunSteps
import ExactSeeds.Robust.Proof.Join.RunSight
/-! # How the acts move two memories side by side -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Engine (Mem)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {φ : ℕ → ℕ} {i : G.H}
  {m₀ μ : G.Mem noRule} {m μ' : G.Mem ρ}

theorem pairs_set {α β : Type} {P : α → β → Prop} {l l' o o'} (h : List.Forall₂ P l l') (k : P o o') (n : ℕ) :
    List.Forall₂ P (l.set n o) (l'.set n o') := by
  induction h generalizing n with
  | nil => exact .nil
  | cons r t ih => cases n; exacts [.cons k t, .cons r (ih _)]
theorem pairs_at {α β : Type} {P : α → β → Prop} {l l'} (h : List.Forall₂ P l l') (n : ℕ) : Option.Rel P l[n]? l'[n]? := by
  induction h generalizing n with
  | nil => exact .none
  | cons r t ih => cases n; exacts [.some r, ih _]
theorem tasks_at (m : G.Mem ρ) (au au' : Bool) (l) :
    update m.tasks au (update (m.tasks au) i l) au' i = if au' = au then l else m.tasks au' i := by
  split_ifs with c
  · subst c; simp only [update_self]
  · rw [update_of_ne c]
theorem tasks_off (m : G.Mem ρ) (au au' : Bool) (l) {j} (c : j ≠ i) : update m.tasks au (update (m.tasks au) i l) au' j = m.tasks au' j := by
  by_cases d : au' = au
  · subst d; rw [update_self, update_of_ne c]
  · rw [update_of_ne d]

namespace Near
theorem refl (m : G.Mem ρ) : Near i m m := ⟨rfl, fun _ _ => ⟨fun _ => rfl, rfl⟩⟩
variable (h : Near i m μ')
include h
theorem named : μ'.named = m.named := by rw [h.same]
theorem streams : μ'.streams = m.streams := by rw [h.same]; rfl
theorem set (au l) : Near i m { μ' with tasks := update μ'.tasks au (update (μ'.tasks au) i l) } :=
  ⟨by rw [h.same], fun j c => ⟨fun au' => (tasks_off μ' au au' l c).trans ((h.others j c).1 au'), (h.others j c).2⟩⟩
theorem put (au n o) : Near i m (μ'.put au i n o) := h.set au _
theorem add (au) : Near i m (μ'.add au i) := h.set au _
theorem trail (l) : Near i m { μ' with trail := l } := ⟨by rw [h.same], h.others⟩
theorem noted (t n u y keep l) : Near i m (noted t μ' i n u y keep l) := (h.put _ n _).trail _
theorem shutting (t r u e v) : Near i m (shutting t μ' i r u e v) :=
  ⟨by rw [h.same]; rfl, fun j c => ⟨(h.others j c).1, (update_of_ne c ..).trans (h.others j c).2⟩⟩
end Near

namespace Views
variable (h : Views H a s φ i m₀ μ μ')
include h
theorem set (au) {l l'} (k : List.Forall₂ (Option.Rel (Sights φ m₀)) l l') (w : ∀ o ∈ l, ∀ y ∈ o, Walked H a s y)
    (w' : ∀ o ∈ l', ∀ y ∈ o, Walked H a s y) : Views H a s φ i m₀ { μ with tasks := update μ.tasks au (update (μ.tasks au) i l) }
      { μ' with tasks := update μ'.tasks au (update (μ'.tasks au) i l') } := by
  refine ⟨fun au' => ?_, fun au' => ?_, h.ended, h.shut⟩ <;> simp only [tasks_at] <;> split_ifs
  exacts [k, h.tasks au', ⟨w, w'⟩, h.walked au']
theorem put (au n) {o o'} (k : Option.Rel (Sights φ m₀) o o') (w : ∀ y ∈ o, Walked H a s y) (w' : ∀ y ∈ o', Walked H a s y) :
    Views H a s φ i m₀ (μ.put au i n o) (μ'.put au i n o') :=
  h.set au (pairs_set (h.tasks au) k n) (fun y l => (List.mem_or_eq_of_mem_set l).elim ((h.walked au).1 y) fun e => e ▸ w)
    fun y l => (List.mem_or_eq_of_mem_set l).elim ((h.walked au).2 y) fun e => e ▸ w'
theorem close (au n) : Views H a s φ i m₀ (μ.put au i n none) (μ'.put au i n none) := h.put au n .none nofun nofun
theorem add (au) : Views H a s φ i m₀ (μ.add au i) (μ'.add au i) :=
  h.set au (List.rel_append (h.tasks au) (.cons .none .nil))
    (fun y l => (List.mem_append.1 l).elim ((h.walked au).1 y) fun e => by cases List.mem_singleton.1 e; nofun)
    fun y l => (List.mem_append.1 l).elim ((h.walked au).2 y) fun e => by cases List.mem_singleton.1 e; nofun
theorem noted {u u'} (k : Sights φ m₀ u u') (g : ∀ f, (walk H a s f).Grown u) (g' : ∀ f, (walk H a s f).Grown u') (n y y' keep l l') :
    Views H a s φ i m₀ (noted (image a.2 s) μ i n u y keep l) (noted (image a.2 s) μ' i n u' y' keep l') := by
  have := h.put u.au n (o := if u.Goes (image a.2 s) ∧ keep then some u else none)
    (o' := if u'.Goes (image a.2 s) ∧ keep then some u' else none) ?_ ?_ ?_
  · unfold Runs.noted
    rw [(like k).au]
    exact ⟨this.tasks, this.walked, this.ended, this.shut⟩
  · rw [(like k).goes]; split_ifs; exacts [.some k, .none]
  · split_ifs with c
    · rintro _ ⟨⟩; exact ⟨c.1, g⟩
    · nofun
  · split_ifs with c
    · rintro _ ⟨⟩; exact ⟨c.1, g'⟩
    · nofun
theorem more {l l'} (k : List.Forall₂ (Entries φ m₀) l l') (w : ∀ z ∈ l, Ending H a s z) (w' : ∀ z ∈ l', Ending H a s z) :
    Views H a s φ i m₀ { μ with ended := update μ.ended i (l ++ μ.ended i) } { μ' with ended := update μ'.ended i (l' ++ μ'.ended i) } := by
  refine ⟨h.tasks, h.walked, ?_, ?_⟩ <;> simp only [update_self]
  · exact List.rel_append k h.ended
  · exact ⟨fun z c => (List.mem_append.1 c).elim (w z) (h.shut.1 z), fun z c => (List.mem_append.1 c).elim (w' z) (h.shut.2 z)⟩
/-- A task is open on both sides or on none. -/
theorem get (au) (n : ℕ) : (∃ u u', (μ.tasks au i)[n]? = some (some u) ∧ (μ'.tasks au i)[n]? = some (some u') ∧ Sights φ m₀ u u' ∧
    Walked H a s u ∧ Walked H a s u') ∨ ((∀ u, (μ.tasks au i)[n]? ≠ some (some u)) ∧ ∀ u, (μ'.tasks au i)[n]? ≠ some (some u)) := by
  have r := pairs_at (h.tasks au) n
  generalize e : (μ.tasks au i)[n]? = o at r
  generalize e' : (μ'.tasks au i)[n]? = o' at r
  rcases r with r | _
  swap; · exact .inr ⟨nofun, nofun⟩
  rcases r with r | _
  · exact .inl ⟨_, _, rfl, rfl, r, (h.walked au).1 _ (List.mem_of_getElem? e) _ rfl, (h.walked au).2 _ (List.mem_of_getElem? e') _ rfl⟩
  · exact .inr ⟨nofun, nofun⟩
end Views

/-- Names that are found among the waiting entries are found on both sides. -/
theorem find_entries {n : ℕ} (inj : Apart φ n) {l l' : List (Refusal Γ × G.Dg × G.Seen)} (k : List.Forall₂ (Entries φ m₀) l l')
    (b : ∀ z ∈ l, z.1.a < z.1.req.attempts.length ∧ z.1.name.1 < n) {x : Name} (c : x.1 < n) :
    Option.Rel (Entries φ m₀) (l.find? (·.1.name = x)) (l'.find? (·.1.name = onName φ x)) := by
  induction k with
  | nil => exact .none
  | @cons z z' _ _ r _ ih =>
    have o := b z List.mem_cons_self
    have e : z'.1.name = onName φ x ↔ z.1.name = x := by
      rw [r.1, ← inj.name o.2 c]
      exact Eq.congr_left (name_onRun o.1)
    simp only [List.find?_cons, e]
    split
    exacts [.some r, ih fun z c => b z (List.mem_cons_of_mem _ c)]
theorem find_all {n : ℕ} (inj : Apart φ n) {l l' : List (Refusal Γ × G.Dg × G.Seen)} (k : List.Forall₂ (Entries φ m₀) l l')
    (b : ∀ z ∈ l, z.1.a < z.1.req.attempts.length ∧ z.1.name.1 < n) : ∀ {xs : List Name}, (∀ x ∈ xs, x.1 < n) →
    Option.Rel (List.Forall₂ (Entries φ m₀)) (xs.mapM fun x => l.find? (·.1.name = x))
      ((xs.map (onName φ)).mapM fun x => l'.find? (·.1.name = x))
  | [], _ => .some .nil
  | x :: xs, c => by
    have r := find_entries inj k b (c x List.mem_cons_self)
    have t := find_all inj k b fun y d => c y (List.mem_cons_of_mem _ d)
    simp only [List.map_cons, List.mapM_cons]
    generalize l.find? _ = o at r
    generalize l'.find? _ = o' at r
    generalize xs.mapM (m := Option) _ = p at t
    generalize (xs.map _).mapM (m := Option) _ = p' at t
    rcases r with r | _
    · rcases t with t | _
      exacts [.some (.cons r t), .none]
    · exact .none
end ExactSeeds.Robust.Join.Proof.Runs
