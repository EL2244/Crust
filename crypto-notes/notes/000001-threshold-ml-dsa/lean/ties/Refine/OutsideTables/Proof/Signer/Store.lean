import Refine.OutsideTables.Statement.Signer
import Refine.OutsideTables.Proof.List.Start
/-! # Changes of the store that keep its shape -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)

@[simp] theorem alter_val {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (f : α → α) : (alter v i f).val = v.val.modify i f := by simp [alter]
/-- The item is free in a held batch. -/
def FreeIn (m : Store) (x : Item) : Prop := ∃ h ∈ m, ridOf h = x.rid ∧ Free h x.kind x.index
/-- The item lies in a held batch and is not free there. -/
def Lent (m : Store) (x : Item) : Prop := ∃ h ∈ m, ridOf h = x.rid ∧ x.index < count h.order x.kind ∧ ¬ Free h x.kind x.index
/-- f keeps names, orders and shapes, and frees no item but those in F. -/
structure Mild (p : Profile) (f : Held → Held) (F : Item → Prop) : Prop where
  rid : ∀ h, (f h).rid = h.rid
  order : ∀ h, (f h).order = h.order
  fit : ∀ h, FitHeld p h → FitHeld p (f h)
  free : ∀ h k i, Free (f h) k i → Free h k i ∨ F ⟨ridOf h, k, i⟩
def Moved (p : Profile) (m m' : Store) (F : Item → Prop) : Prop := ∃ f, Mild p f F ∧ m' = m.map f
variable {p : Profile} {m m' m'' : Store} {F G : Item → Prop}

theorem Moved.refl (m F) : Moved p m m F := ⟨id, ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ _ => .inl⟩, by simp⟩
theorem Moved.trans (a : Moved p m m' F) (b : Moved p m' m'' F) : Moved p m m'' F := by
  obtain ⟨f, hf, rfl⟩ := a; obtain ⟨g, hg, rfl⟩ := b
  refine ⟨g ∘ f, ⟨fun h => (hg.rid _).trans (hf.rid h), fun h => (hg.order _).trans (hf.order h), fun h c => hg.fit _ (hf.fit h c),
    fun h k i c => (hg.free _ k i c).elim (hf.free h k i) fun c => .inr ?_⟩, by simp⟩
  rwa [ridOf, hf.rid] at c
theorem Moved.mono (a : Moved p m m' F) (e : ∀ x, F x → G x) : Moved p m m' G :=
  let ⟨f, hf, q⟩ := a; ⟨f, ⟨hf.rid, hf.order, hf.fit, fun h k i c => (hf.free h k i c).imp_right (e _)⟩, q⟩
theorem Moved.rids (a : Moved p m m' F) : m'.map ridOf = m.map ridOf := by
  obtain ⟨f, hf, rfl⟩ := a; simp [ridOf, hf.rid]
theorem Moved.length (a : Moved p m m' F) : m'.length = m.length := by simpa using congrArg List.length a.rids
theorem Moved.fit (a : Moved p m m' F) (h : ∀ h ∈ m, FitHeld p h) : ∀ h ∈ m', FitHeld p h := by
  obtain ⟨f, hf, rfl⟩ := a
  exact List.forall_mem_map.2 fun x hx => hf.fit x (h x hx)
theorem Moved.free (a : Moved p m m' F) {x} (h : FreeIn m' x) : FreeIn m x ∨ F x := by
  obtain ⟨f, hf, rfl⟩ := a
  obtain ⟨_, hz, e, c⟩ := h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  rw [ridOf, hf.rid, ← ridOf] at e
  exact (hf.free y _ _ c).imp (fun c => ⟨y, hy, e, c⟩) fun c => by rwa [e] at c
theorem Moved.lent (a : Moved p m m' F) {x} (h : Lent m x) (c : ¬ F x) : Lent m' x := by
  obtain ⟨f, hf, rfl⟩ := a
  obtain ⟨y, hy, e, l, n⟩ := h
  exact ⟨f y, List.mem_map_of_mem hy, by rw [ridOf, hf.rid]; exact e, by rwa [hf.order],
    fun d => (hf.free y _ _ d).elim n fun d => c (by rwa [e] at d)⟩
theorem moved_at (m : Store) (x : Item) {g : Held → Held} (a : ∀ h, (g h).rid = h.rid) (b : ∀ h, (g h).order = h.order)
    (c : ∀ h, FitHeld p h → FitHeld p (g h)) (d : ∀ h k i, Free (g h) k i → Free h k i ∨ F x ∧ k = x.kind ∧ i = x.index) : Moved p m (m.at x g) F := by
  refine ⟨_, ⟨fun h => ?_, fun h => ?_, fun h e => ?_, fun h k i e => ?_⟩, rfl⟩ <;> split at *
  exacts [a h, rfl, b h, rfl, c h e, e, (d h k i e).imp_right fun ⟨u, v, w⟩ => by rwa [‹ridOf h = _›, v, w], .inl e]

theorem free_two (h : Held) {k : ℕ} (c : 2 ≤ k) (i) : Free h k i ↔ Free h 2 i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' c; rfl
theorem mem_modify {α : Type} {l : List α} {i : ℕ} {a x : α} (h : x ∈ l.modify i fun _ => a) : x ∈ l ∨ x = a := by
  obtain ⟨j, e⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_modify] at e
  obtain ⟨y, ey, e⟩ := Option.map_eq_some_iff.1 e
  split at e
  exacts [.inr e.symm, .inl (e ▸ List.mem_of_getElem? ey)]
theorem spent_rid (k i h) : (spent k i h).rid = h.rid := by unfold spent; split <;> rfl
theorem spent_order (k i h) : (spent k i h).order = h.order := by unfold spent; split <;> rfl
theorem spent_fit (k i h) (c : FitHeld p h) : FitHeld p (spent k i h) := by
  unfold spent
  split
  · exact ⟨c.order, by simpa using c.counts, fun t ht => (mem_modify (a := none) (by simpa using ht)).elim (c.items.1 t) nofun, c.items.2⟩
  · exact ⟨c.order, by simpa using c.counts, c.items⟩
  · exact ⟨c.order, by simpa using c.counts, c.items.1, fun t ht => (mem_modify (a := none) (by simpa using ht)).elim (c.items.2 t) nofun⟩
theorem none_at {α : Type} {l : List (Option α)} {i j : ℕ} (c : ((l.modify i fun _ => none)[j]?.join).isSome) : (l[j]?.join).isSome ∧ j ≠ i := by
  rw [List.getElem?_modify] at c
  by_cases e : i = j
  · cases h : l[j]? <;> simp [h, e] at c
  · exact ⟨by simpa [e] using c, Ne.symm e⟩
theorem spent_free {k i h k' i'} (c : Free (spent k i h) k' i') : Free h k' i' ∧ ¬ (k' = k ∧ i' = i) := by
  rcases k with _ | _ | k <;> rcases k' with _ | _ | k' <;> try exact ⟨c, by omega⟩
  · exact (none_at (by simpa only [spent, Free, alter_val] using c)).imp_right fun a b => a b.2
  · have c : (h.kits.val.modify i fun _ => false)[i']? = some true := by simpa only [spent, Free, alter_val] using c
    rw [List.getElem?_modify] at c
    by_cases e : i = i'
    · cases h : h.kits.val[i']? <;> simp [h, e] at c
    · exact ⟨by simpa [e, Free] using c, fun b => e b.2.symm⟩
  · exact (none_at (by simpa only [spent, Free, alter_val] using c)).imp_right fun a b => a b.2
theorem modify_same {α : Type} {l : List α} {i : ℕ} {a : α} (h : ∀ x ∈ l[i]?, x = a) : (l.modify i fun _ => a) = l :=
  List.ext_getElem? fun j => by
    rw [List.getElem?_modify]
    cases e : l[j]? with
    | none => rfl
    | some x => exact congrArg some (by split; exacts [(h x (by rwa [‹i = j›])).symm, rfl])
theorem spent_same {k i h} (c : ¬ Free h k i) : spent k i h = h := by
  have none {α : Type} {l : List (Option α)} (c : ¬ (l[i]?.join).isSome) : ∀ x ∈ l[i]?, x = none := fun x e => by
    rw [Option.mem_def.1 e] at c; cases x; exacts [rfl, absurd rfl c]
  rcases k with _ | _ | k
  · exact congrArg (fun v => { h with attempts := v }) (alloc.vec.Vec.ext _ h.attempts ((alter_val ..).trans (modify_same (none c))))
  · refine congrArg (fun v => { h with kits := v }) (alloc.vec.Vec.ext _ h.kits ((alter_val ..).trans (modify_same fun x e => ?_)))
    cases x; exacts [rfl, absurd e c]
  · exact congrArg (fun v => { h with coins := v }) (alloc.vec.Vec.ext _ h.coins ((alter_val ..).trans (modify_same (none c))))
theorem moved_spent (m : Store) (x : Item) (k i) : Moved p m (m.at x (spent k i)) F :=
  moved_at m x (spent_rid k i) (spent_order k i) (spent_fit k i) fun _ _ _ c => .inl (spent_free c).1
theorem not_free_at (m : Store) (x : Item) : ¬ FreeIn (m.at x (spent x.kind x.index)) x := by
  rintro ⟨_, hy, e, c⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
  split at c
  · exact (spent_free c).2 ⟨rfl, rfl⟩
  · rw [if_neg ‹_›] at e; exact ‹¬ _› e
/-- All these items are spent. -/
theorem spend_all (l : List Item) : ∀ m : Store, let m' := l.foldl (fun m x => m.at x (spent x.kind x.index)) m
    Moved p m m' (fun _ => False) ∧ ∀ x ∈ l, ¬ FreeIn m' x := by
  induction l with
  | nil => exact fun m => ⟨.refl .., nofun⟩
  | cons a l ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (m.at a (spent a.kind a.index))
    refine ⟨(moved_spent ..).trans h1, fun x hx => (List.mem_cons.1 hx).elim (fun e c => ?_) (h2 x)⟩
    exact (h1.free c).elim (e ▸ not_free_at m a) id

/-- What a position frees. -/
def Frees (x : Place) (y : Item) : Prop := y = x.attempt ∧ x.step ≠ .Answered ∨ y = x.kit ∧ x.step = .Listed
theorem moved_release (x : Place) (fit : FitAttempt p x.took) (k0 : x.attempt.kind = 0) (k1 : x.kit.kind = 1) (m : Store) :
    Moved p m (release x m) (Frees x) := by
  have a (m : Store) (c : x.step ≠ .Answered) : Moved p m (m.at x.attempt fun h =>
      { h with attempts := alter h.attempts x.attempt.index fun _ => some x.took }) (Frees x) := by
    refine moved_at m _ (fun _ => rfl) (fun _ => rfl) (fun h f => ⟨f.order, by simpa using f.counts, fun t ht => ?_, f.items.2⟩) fun h k i e => ?_
    · exact (mem_modify (by simpa using ht)).elim (f.items.1 t) fun e => by cases e; exact fit
    · rcases k with _ | _ | k
      · by_cases d : x.attempt.index = i
        · exact .inr ⟨.inl ⟨rfl, c⟩, k0.symm, d.symm⟩
        · exact .inl (by simpa [Free, List.getElem?_modify, d] using e)
      all_goals exact .inl e
  have b (m : Store) (c : x.step = .Listed) : Moved p m (m.at x.kit fun h => { h with kits := alter h.kits x.kit.index fun _ => true }) (Frees x) := by
    refine moved_at m _ (fun _ => rfl) (fun _ => rfl) (fun h f => ⟨f.order, by simpa using f.counts, f.items⟩) fun h k i e => ?_
    rcases k with _ | _ | k
    · exact .inl e
    · by_cases d : x.kit.index = i
      · exact .inr ⟨.inr ⟨rfl, c⟩, k1.symm, d.symm⟩
      · exact .inl (by simpa [Free, List.getElem?_modify, d] using e)
    · exact .inl e
  unfold release
  dsimp only
  split <;> split
  exacts [(a _ ‹_›).trans (b _ ‹_›), b _ ‹_›, a _ ‹_›, .refl ..]
theorem moved_releases (l : List Place) (h : ∀ x ∈ l, FitAttempt p x.took ∧ x.attempt.kind = 0 ∧ x.kit.kind = 1) (m : Store) :
    Moved p m (l.foldr release m) fun y => ∃ x ∈ l, Frees x y := by
  induction l with
  | nil => exact .refl ..
  | cons a l ih =>
    obtain ⟨u, v, w⟩ := h a (by simp)
    exact ((ih fun x hx => h x (by simp [hx])).mono fun _ ⟨x, hx, c⟩ => ⟨x, by simp [hx], c⟩).trans
      ((moved_release a u v w _).mono fun _ c => ⟨a, by simp, c⟩)
theorem frees_mem {o : Opened} {x y} (hx : x ∈ o.places) (h : Frees x y) : y ∈ o.items :=
  List.mem_flatMap.2 ⟨x, hx, by rcases h with h | h <;> simp [h.1]⟩

end Refine.OutsideTables.Proof.Sign
