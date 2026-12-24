import ExactSeeds.Robust.Proof.ProgressDefs
import ExactSeeds.Robust.Proof.Fronts
/-! Progress: the trace follows the tasks of the parties, whatever stands behind the order of acts. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

variable {X : Setup} {L L' : Trace X} {m : X.Mem} {i : X.G.H} {n : ℕ} {au : Bool}
/-- The trace knows the task number `n` of party `i`. -/
def Knows (L : Trace X) (au : Bool) (i : X.G.H) (n : ℕ) : X.G.Task → Prop
  | .run r _ => au = false ∧ r ∈ L.started
  | .audit l => au = true ∧ (∀ y ∈ l, y.req ∈ L.started) ∧ (L.opened i)[n]? = some (l.map (·.name))
/-- The trace knows all open tasks and all refused attempts. -/
structure Told (L : Trace X) (m : X.Mem) : Prop where
  length : ∀ i, (L.opened i).length = (m.tasks true i).length
  tasks : ∀ au i n u, (m.tasks au i)[n]? = some (some u) → Knows L au i n u.task
  ended : ∀ i, ∀ z ∈ m.ended i, z.1.req ∈ L.started
theorem Knows.kind {u : X.G.Sight} (h : Knows L au i n u.task) : u.au = au := by
  rcases u with ⟨_ | _⟩
  · rw [h.1]; simp only [Sight.au, Sight.mode]; split <;> simp
  · rw [h.1]; simp [Sight.au, Sight.mode]
theorem Knows.more {k} (h : Knows L au i n k) (s : L.started ⊆ L'.started) (o : ∀ l, (L.opened i)[n]? = some l → (L'.opened i)[n]? = some l) :
    Knows L' au i n k := by
  cases k
  exacts [⟨h.1, s h.2⟩, ⟨h.1, fun y hy => s (h.2.1 y hy), o _ h.2.2⟩]
theorem Told.start : Told (X := X) (.start X) (Mem.start _ _) := ⟨fun _ => rfl, fun _ _ _ _ => nofun, fun _ _ => nofun⟩
namespace Told
variable (k : Told L m)
include k
theorem more (s : L.started ⊆ L'.started) (o : L'.opened = L.opened) : Told L' m :=
  ⟨o ▸ k.length, fun au i n u h => (k.tasks au i n u h).more s fun _ => o ▸ id, fun i z h => s (k.ended i z h)⟩
theorem put (au i n) {x : Option X.G.Sight} (hx : ∀ u ∈ x, Knows L au i n u.task) : Told L (m.put au i n x) := by
  refine ⟨fun j => (k.length j).trans ?_, fun b j n' u hu => ?_, k.ended⟩
  · cases au
    · simp [Mem.put]
    · by_cases e : j = i
      · subst e; simp [Mem.put]
      · simp [Mem.put, e]
  by_cases e : b = au ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    simp only [Mem.put, update_self, List.getElem?_set] at hu
    split_ifs at hu with c
    · exact c ▸ hx u (Option.some.inj hu)
    · exact k.tasks _ _ _ _ hu
  · refine k.tasks b j n' u ?_
    by_cases e' : b = au
    · subst e'; simpa only [Mem.put, update_self, update_of_ne (show j ≠ i from fun c => e ⟨rfl, c⟩)] using hu
    · simpa only [Mem.put, update_of_ne e'] using hu
omit k in
theorem added (au i) {b j} {n : ℕ} {u} (hu : ((m.add au i).tasks b j)[n]? = some (some u)) : (m.tasks b j)[n]? = some (some u) := by
  by_cases e' : b = au
  · subst e'
    by_cases e : j = i
    · subst e
      simp only [Mem.add, update_self, List.getElem?_append] at hu
      split_ifs at hu
      · exact hu
      · cases List.mem_singleton.1 (List.mem_of_getElem? hu)
    · simpa [Mem.add, e] using hu
  · simpa [Mem.add, e'] using hu
theorem addRun (i) : Told L (m.add false i) :=
  ⟨fun j => by simpa [Mem.add] using k.length j, fun b j n u hu => k.tasks b j n u (added _ _ hu), k.ended⟩
theorem addAudit (i l) : Told { L with opened := update L.opened i (L.opened i ++ [l]) } (m.add true i) := by
  refine ⟨fun j => ?_, fun b j n u hu => (k.tasks b j n u (added _ _ hu)).more (List.Subset.refl _) fun l' h => ?_, k.ended⟩
  · by_cases e : j = i
    · subst e; simpa [Mem.add] using k.length j
    · simpa [Mem.add, e] using k.length j
  · by_cases e : j = i
    · subst e
      simp only [update_self]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
    · simpa [e] using h
theorem withEnded (i) {l} (hl : ∀ z ∈ l, z.1.req ∈ L.started) : Told L { m with ended := update m.ended i l } := by
  refine ⟨k.length, k.tasks, fun j z hz => ?_⟩
  by_cases e : j = i
  · subst e; exact hl z (by simpa using hz)
  · exact k.ended j z (by simpa [e] using hz)
theorem restart (i) : Told L { m with
    tasks := fun au => update (m.tasks au) i ((m.tasks au i).map fun _ => none), ended := update m.ended i []
    trail := update m.trail i [] } := by
  have k' : Told L { m with tasks := fun au => update (m.tasks au) i ((m.tasks au i).map fun _ => none) } := by
    refine ⟨fun j => (k.length j).trans ?_, fun b j n u hu => k.tasks b j n u ?_, k.ended⟩
    · by_cases e : j = i
      · subst e; simp
      · simp [e]
    · by_cases e : j = i
      · subst e
        simp only [update_self] at hu
        obtain ⟨_, -, c⟩ := List.mem_map.1 (List.mem_of_getElem? hu)
        cases c
      · simpa [e] using hu
  have := k'.withEnded i (l := []) nofun
  exact ⟨this.length, this.tasks, this.ended⟩
end Told
theorem names_of_mapM {l : List Name} {E r : List X.Shut} (e : (l.mapM fun a => E.find? (·.1.name = a)) = some r) :
    r.map (·.1.name) = l := by
  induction l generalizing r with
  | nil => obtain rfl : [] = r := Option.some.inj e; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, bs, hbs, rfl⟩ := e
    have := List.find?_some hb
    rw [List.map_cons, ih hbs, of_decide_eq_true this]

variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {up : (y : Q₀) → Prog Q R (R₀ y)} {calls : (z : X.G.Hash) → Prog Q R z.Ans}
  {hash : Bytes → Prog Q R Out} {side : X.G.Side X.ρ Q R τ} {x : τ}
theorem leaves_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : Leaves P a) (hb : Leaves P b) :
    Leaves P (if c then a else b) := by split_ifs <;> assumption
/-- The answer is a message, a reveal or a stop, and the trace knows the new memory. -/
def Spoke (L : Trace X) (r : X.G.Answer X.ρ × X.Mem × τ) : Prop := (r.1 ≠ .refused ∧ ∀ y, r.1 ≠ .plain y) ∧ Told L r.2.1
theorem Told.closes (k : Told L m) : Leaves (Spoke L) (closes side m i au n x) :=
  leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => ⟨⟨nofun, nofun⟩, k.put _ _ _ nofun⟩
theorem Told.speaks (k : Told L m) {u : X.G.Sight} {a} (h : Knows L au i n a) (e : u.task = a) (last root) :
    Leaves (Spoke L) (speaks X.pk side m i n u last root x) := by
  subst e
  have note (keep : Prop) (l : List X.G.Said) : Told L
      { m.put u.au i n (if u.Goes X.pk.2 ∧ keep then some u else none) with trail := update m.trail i l } := by
    have := k.put u.au i n (x := if u.Goes X.pk.2 ∧ keep then some u else none) fun v hv => by
      split at hv
      · cases hv; exact h.kind ▸ h
      · cases hv
    exact ⟨this.length, this.tasks, this.ended⟩
  refine leaves_then fun y => leaves_ite (leaves_then fun z => ?_) (leaves_then fun z => ⟨⟨nofun, nofun⟩, note _ _⟩)
  split
  · exact ⟨⟨nofun, nofun⟩, note _ _⟩
  · exact k.closes
theorem Told.takes (k : Told L m) {u : X.G.Sight} (h : Knows L au i n u.task) (e root) :
    Leaves (Spoke L) (takes calls hash X.pk side m i n u e root x) := by
  refine leaves_then fun y => leaves_ite k.closes ?_
  split
  · exact leaves_ite k.closes (k.speaks h (by rfl) _ _)
  · rename_i r l q
    have ends {l'} (c : ∀ z ∈ l', z.1.req = r) : Told L { m with ended := update m.ended i (l' ++ m.ended i) } := k.withEnded i fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · rw [q] at h
        exact c z hz ▸ h.2
      · exact k.ended i z hz
    refine leaves_then fun ch => leaves_ite k.closes (leaves_then fun z => leaves_ite ⟨⟨nofun, nofun⟩, (ends ?_).put _ _ _ nofun⟩
      ((ends ?_).speaks h (by rfl) _ _))
    all_goals
      intro z hz
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
      rfl
theorem note_of_reply (L : Trace X) (i au n e root list y) : (L.note (.reply i au n e root list) y).started = L.started ∧
    (L.note (.reply i au n e root list) y).opened = L.opened := by
  unfold Trace.note
  split <;> simp_all
/-- Each act keeps the trace in step with the memory. -/
theorem Told.front (k : Told L m) (q : X.G.Ask X.ρ) :
    Leaves (fun r => Told (L.note q r.1) r.2.1) (front up calls hash X.pk side (.inr q) (m, x)) := by
  have same {m' : X.Mem} (a : m'.tasks = m.tasks) (b : m'.ended = m.ended) : Told L m' := ⟨a ▸ k.length, a ▸ k.tasks, b ▸ k.ended⟩
  have any {α} (p : Prog Q R α) := leaves_all (P := fun _ => True) (fun _ => trivial) p
  cases q with
  | fix => unfold Engine.front; dsimp only; split_ifs <;> exact same rfl rfl
  | plain y =>
    refine leaves_mono (P := fun r => Told L r.2.1) ?_ fun r h => h.more (by cases y <;> exact List.Subset.refl _) (by cases y <;> rfl)
    unfold Engine.front; dsimp only
    split
    all_goals first
      | exact k
      | exact leaves_map (any _) fun _ _ => same rfl rfl
      | exact leaves_map (any _) fun _ _ => k.put _ _ _ nofun
      | exact leaves_map (any _) fun _ _ => k.restart _
  | offer y =>
    unfold Engine.front; dsimp only; split_ifs
    · exact k
    · exact leaves_map (any _) fun g _ => (same (m' := m.offer g y) rfl rfl).more (List.Subset.refl _) rfl
  | go g =>
    unfold Engine.front; dsimp only; split
    · refine leaves_then fun _ => ?_
      split <;> exact same rfl rfl
    · exact k
  | verdict =>
    unfold Engine.front; dsimp only
    refine leaves_then fun _ => ?_
    split
    · split_ifs <;> exact same rfl rfl
    · exact k
  | start i r l =>
    have k' : Told { L with started := r :: L.started } m := k.more (List.subset_cons_self ..) rfl
    unfold Engine.front; dsimp only; split_ifs
    · refine leaves_then fun _ => ?_
      split
      · exact leaves_then fun g => leaves_mono ((k'.addRun i).speaks (au := false) (a := .run r l) ⟨rfl, List.mem_cons_self⟩ rfl _ _) fun _ h => h.2
      · exact k'
    · exact k'
  | audit i l =>
    unfold Engine.front; dsimp only; split
    · rename_i y ys e
      refine leaves_then fun _ => ?_
      split
      · refine leaves_then fun g => leaves_mono ((k.addAudit i l).speaks (au := true) (a := .audit ((y :: ys).map (·.1)))
          ⟨rfl, fun z hz => ?_, ?_⟩ rfl _ _) ?_
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
          obtain ⟨a, -, e'⟩ := mem_of_mapM e w hw
          exact k.ended i w (List.mem_of_find?_eq_some e')
        · simp only [update_self]
          rw [← k.length i, List.getElem?_concat_length, List.map_map]
          exact congrArg some (names_of_mapM e).symm
        · rintro ⟨y, r⟩ ⟨⟨a, -⟩, h⟩
          cases y <;> first | exact (a rfl).elim | exact h
      · exact k
    · exact k
  | reply i au n e root list =>
    have fin (y) {m'} (h : Told L m') : Told (L.note (.reply i au n e root list) y) m' :=
      h.more (fun _ c => (note_of_reply L i au n e root list y).1 ▸ c) (note_of_reply ..).2
    unfold Engine.front; dsimp only; split
    · rename_i u run
      have tk (x) := leaves_mono (k.takes (calls := calls) (hash := hash) (side := side) (x := x) (k.tasks _ _ _ _ run) e root)
        fun r h => fin r.1 h.2
      exact leaves_ite (leaves_then fun _ => leaves_ite (leaves_mono k.closes fun r h => fin _ h.2)
        (leaves_ite (fin _ (k.put _ _ _ nofun)) (tk _))) (tk _)
    · exact fin _ k
  | account j l =>
    unfold Engine.front; dsimp only; split_ifs
    · refine leaves_then fun _ => ?_
      split
      · exact k
      · refine leaves_then fun _ => ?_
        split
        · exact leaves_then fun _ => same rfl rfl
        · exact same rfl rfl
    · exact k
  | answer l y =>
    unfold Engine.front; dsimp only; split_ifs
    · refine leaves_then fun _ => ?_
      split_ifs
      · exact leaves_map (any _) fun _ _ => k
      · exact k
    · exact k
end ExactSeeds.Robust.Proof.Progress
