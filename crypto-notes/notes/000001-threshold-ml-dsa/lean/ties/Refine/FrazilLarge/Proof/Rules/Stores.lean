import Refine.FrazilLarge.Proof.Rules.Steps
/-! # Free names in a stock -/
noncomputable section
namespace Refine.FrazilLarge.Holder.Rule
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.stock (Held)
open frazil_large.list (Position)
open Common (Bytes)
open Refine.Frazil (Ident)

variable {α : Type}
def dig (h : Held) : Bytes := bytes h.digest.val
def Has (f : Held → alloc.vec.Vec (Option α)) (s : Store) (x : Ident) : Prop := ∃ h ∈ s, dig h = x.1 ∧ (f h).val[x.2]?.join ≠ none
theorem remap_get {β : Type} (v : alloc.vec.Vec β) (f : ℕ → β → β) (k : ℕ) : (remap v f).val[k]? = v.val[k]?.map (f k) := by simp [remap]
theorem put_get {β : Type} (v : alloc.vec.Vec β) (i k : ℕ) (x : β) : (putAt v i x).val[k]? = v.val[k]?.map fun y => if k = i then x else y := remap_get ..
theorem digs_modify (s : Store) (i : ℕ) {g : Held → Held} (e : ∀ h, dig (g h) = dig h) : (s.modify i g).map dig = s.map dig := by
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map, List.getElem?_modify]
  cases s[j]? <;> simp
  split <;> simp [e]
theorem mem_modify {s : Store} {i g h'} (m : h' ∈ s.modify i g) : ∃ j h, s[j]? = some h ∧ h' = if i = j then g h else h := by
  obtain ⟨j, e⟩ := List.getElem?_of_mem m
  rw [List.getElem?_modify] at e
  obtain ⟨h, a, b⟩ := Option.map_eq_some_iff.1 e
  exact ⟨j, h, a, b.symm⟩
/-- A change of batch i that keeps its digest offers what stood, or a place that meets new. -/
theorem has_modify {f : Held → alloc.vec.Vec (Option α)} {s : Store} {i g x} (e : ∀ h, dig (g h) = dig h) (new : Prop)
    (c : ∀ h, s[i]? = some h → dig h = x.1 → (f (g h)).val[x.2]?.join ≠ none → (f h).val[x.2]?.join ≠ none ∨ new) (m : Has f (s.modify i g) x) :
    Has f s x ∨ new := by
  obtain ⟨h', m, a, b⟩ := m
  obtain ⟨j, h, hj, rfl⟩ := mem_modify m
  by_cases z : i = j
  · subst z
    rw [if_pos rfl] at a b
    exact (c h hj ((e h).symm.trans a) b).imp_left fun b => ⟨h, List.mem_of_getElem? hj, (e h).symm.trans a, b⟩
  · rw [if_neg z] at a b
    exact .inl ⟨h, List.mem_of_getElem? hj, a, b⟩
theorem has_keep {f : Held → alloc.vec.Vec (Option α)} {s : Store} {i g x} (e : ∀ h, dig (g h) = dig h)
    (c : ∀ h (k : ℕ), (f (g h)).val[k]?.join ≠ none → (f h).val[k]?.join ≠ none) (m : Has f (s.modify i g) x) : Has f s x :=
  (has_modify e False (fun h _ _ b => .inl (c h _ b)) m).resolve_right id
theorem put_none {v : alloc.vec.Vec (Option α)} {i k} (h : (putAt v i none).val[k]?.join ≠ none) : v.val[k]?.join ≠ none ∧ k ≠ i := by
  rw [put_get] at h
  by_cases z : k = i <;> cases e : v.val[k]? <;> simp_all
/-- A place that is emptied offers nothing, if digests differ. -/
theorem has_gone {f : Held → alloc.vec.Vec (Option α)} {s : Store} {i g k d} (nd : (s.map dig).Nodup)
    (c : ∀ h, f (g h) = putAt (f h) k none) (at' : (s.map dig)[i]? = some d) : ¬ Has f (s.modify i g) (d, k) := by
  rintro ⟨h', m, a, b⟩
  obtain ⟨j, h, hj, rfl⟩ := mem_modify m
  by_cases z : i = j
  · rw [if_pos z, c] at b
    exact (put_none b).2 rfl
  · rw [if_neg z] at a
    have : (s.map dig)[j]? = some d := by simp [hj, a]
    exact z ((List.getElem?_inj (List.getElem?_eq_some_iff.1 at').1 nd).1 (at'.trans this.symm))

/-- s' offers no more than s. -/
structure Sub (s' s : Store) : Prop where
  digs : (s'.map dig).Sublist (s.map dig)
  coins : ∀ x, Has (·.coins) s' x → Has (·.coins) s x
  kits : ∀ x, Has (·.kits) s' x → Has (·.kits) s x
  attempts : ∀ x, Has (·.attempts) s' x → Has (·.attempts) s x
theorem Sub.refl (s : Store) : Sub s s := ⟨.refl _, fun _ => id, fun _ => id, fun _ => id⟩
theorem Sub.trans {a b c : Store} (h : Sub a b) (h' : Sub b c) : Sub a c :=
  ⟨h.digs.trans h'.digs, fun x m => h'.coins x (h.coins x m), fun x m => h'.kits x (h.kits x m), fun x m => h'.attempts x (h.attempts x m)⟩
theorem Sub.of_sublist {a b : Store} (h : a.Sublist b) : Sub a b :=
  ⟨h.map _, fun _ ⟨y, m, z⟩ => ⟨y, h.subset m, z⟩, fun _ ⟨y, m, z⟩ => ⟨y, h.subset m, z⟩, fun _ ⟨y, m, z⟩ => ⟨y, h.subset m, z⟩⟩
theorem Sub.modify (s : Store) (i : ℕ) {g : Held → Held} (e : ∀ h, dig (g h) = dig h)
    (c : ∀ h (k : ℕ), (g h).coins.val[k]?.join ≠ none → h.coins.val[k]?.join ≠ none) (k : ∀ h (k : ℕ), (g h).kits.val[k]?.join ≠ none → h.kits.val[k]?.join ≠ none)
    (a : ∀ h (k : ℕ), (g h).attempts.val[k]?.join ≠ none → h.attempts.val[k]?.join ≠ none) : Sub (s.modify i g) s :=
  ⟨(digs_modify s i e).symm ▸ .refl _, fun _ => has_keep e c, fun _ => has_keep e k, fun _ => has_keep e a⟩
theorem Sub.erased (s : Store) (i : ℕ) (hit : ℕ → Prop) : Sub (s.modify i (erased hit)) s := by
  have f {β : Type} (v : alloc.vec.Vec (Option β)) (k : ℕ) (h : (remap v fun k y => if hit k then none else y).val[k]?.join ≠ none) : v.val[k]?.join ≠ none := by
    rw [remap_get] at h
    by_cases z : hit k <;> cases e : v.val[k]? <;> simp_all
  exact .modify s i (g := Holder.erased hit) (fun _ => rfl) (fun _ => f _) (fun _ => f _) fun _ => f _
theorem Sub.took {s : Store} {i h b h'} (e : s[i]? = some h) (t : Took h b h') : Sub (s.set i h') s := by
  have mem : ∀ y ∈ s.set i h', y ∈ s ∨ y = h' := fun y => List.mem_or_eq_of_mem_set
  have hs := List.mem_of_getElem? e
  obtain ⟨t1, t2, t3⟩ := t
  have d : dig h' = dig h := by rw [t1]; rfl
  refine ⟨?_, fun x ⟨y, m, z⟩ => ?_, fun x ⟨y, m, z⟩ => ?_, fun x ⟨y, m, z⟩ => ?_⟩
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    rw [List.map_set, d, ← List.getElem_map dig (h := by simpa using lt), List.set_getElem_self]
  · rcases mem y m with m | rfl
    exacts [⟨y, m, z⟩, ⟨h, hs, d ▸ z.1, by rw [t1] at z; exact z.2⟩]
  · rcases mem y m with m | rfl
    exacts [⟨y, m, z⟩, ⟨h, hs, d ▸ z.1, by rw [t1] at z; exact z.2⟩]
  · rcases mem y m with m | rfl
    · exact ⟨y, m, z⟩
    · refine ⟨h, hs, d ▸ z.1, fun n => z.2 ?_⟩
      rcases c : h.attempts.val[x.2]? with _ | a
      · rw [List.getElem?_eq_none (by rw [t2]; exact List.getElem?_eq_none_iff.1 c)]; rfl
      · obtain rfl : a = none := by simpa [c] using n
        have := t3 x.2 none c
        simp only [Option.filter] at this
        rw [this]; rfl
theorem name_length (x : Position) : (attemptName x).1.length = 64 := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show x.names.val.length = 2 by simp)
  simp [attemptName, e, ident]
theorem freed_has (l : List Position) : ∀ s : Store, let s' := l.foldl Memory.freed s
    s'.map dig = s.map dig ∧ (∀ x, Has (·.coins) s' x → Has (·.coins) s x) ∧ (∀ x, Has (·.kits) s' x → Has (·.kits) s x) ∧
      ∀ x, Has (·.attempts) s' x → Has (·.attempts) s x ∨ x ∈ l.map attemptName := by
  induction l with
  | nil => exact fun s => ⟨rfl, fun _ => id, fun _ => id, fun _ => .inl⟩
  | cons y l ih =>
    intro s
    obtain ⟨a, b, c, d⟩ := ih (Memory.freed s y)
    have one : (Memory.freed s y).map dig = s.map dig ∧ (∀ x, Has (·.coins) (Memory.freed s y) x → Has (·.coins) s x) ∧
        (∀ x, Has (·.kits) (Memory.freed s y) x → Has (·.kits) s x) ∧ ∀ x, Has (·.attempts) (Memory.freed s y) x → Has (·.attempts) s x ∨ x = attemptName y := by
      unfold Memory.freed
      rcases e : s.batch (attemptName y).1 with _ | i
      · exact ⟨rfl, fun _ => id, fun _ => id, fun _ => .inl⟩
      · let g : Held → Held := fun h => { h with attempts := putAt h.attempts (attemptName y).2 (some y.attempt) }
        refine ⟨digs_modify s i (g := g) fun _ => rfl, fun _ => has_keep (g := g) (fun _ => rfl) fun _ _ => id,
          fun _ => has_keep (g := g) (fun _ => rfl) fun _ _ => id, fun x => has_modify (g := g) (fun _ => rfl) _ fun h hi hd n => ?_⟩
        by_cases z : x.2 = (attemptName y).2
        · obtain ⟨lt, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
          obtain rfl : s[i] = h := (List.getElem?_eq_some_iff.1 hi).2
          have := (of_decide_eq_true p).eq_of_length (by simp [name_length])
          exact .inr (Prod.ext (hd.symm.trans this.symm) z)
        · rw [put_get] at n
          exact .inl (by simpa [z] using n)
    refine ⟨a.trans one.1, fun x m => one.2.1 x (b x m), fun x m => one.2.2.1 x (c x m), fun x m => ?_⟩
    rcases d x m with m | m
    · exact (one.2.2.2 x m).imp_right fun e => by simp [e]
    · exact .inr (List.mem_cons_of_mem _ m)
/-- The batch of an item stands at its place. -/
def At (d : List Bytes) (x : ℕ × view.Name) : Prop := d[x.1]? = some (ident x.2).1
theorem lent_has (l : List ((ℕ × view.Name) × ℕ × view.Name)) : ∀ s : Store, (s.map dig).Nodup → (∀ x ∈ l, At (s.map dig) x.1 ∧ At (s.map dig) x.2) →
    let s' := l.foldl Memory.lent s
    s'.map dig = s.map dig ∧ Sub s' s ∧ ∀ x ∈ l, ¬ Has (·.attempts) s' (ident x.1.2) ∧ ¬ Has (·.kits) s' (ident x.2.2) := by
  induction l with
  | nil => exact fun s _ _ => ⟨rfl, .refl _, by simp⟩
  | cons y l ih =>
    intro s nd h
    let g₁ : Held → Held := fun h => { h with attempts := putAt h.attempts y.1.2.index.val none }
    let g₂ : Held → Held := fun h => { h with kits := putAt h.kits y.2.2.index.val none }
    let s₁ := s.modify y.1.1 g₁
    have d₁ : s₁.map dig = s.map dig := digs_modify _ _ (g := g₁) fun _ => rfl
    have d₂ : (Memory.lent s y).map dig = s.map dig := (digs_modify _ _ (g := g₂) fun _ => rfl).trans d₁
    have u₁ : Sub s₁ s := .modify _ _ (g := g₁) (fun _ => rfl) (fun _ _ => id) (fun _ _ => id) fun _ _ z => (put_none z).1
    have u₂ : Sub (Memory.lent s y) s₁ := .modify _ _ (g := g₂) (fun _ => rfl) (fun _ _ => id) (fun _ _ z => (put_none z).1) fun _ _ => id
    obtain ⟨a, b, c⟩ := ih (Memory.lent s y) (d₂ ▸ nd) fun x hx => d₂ ▸ h x (List.mem_cons_of_mem _ hx)
    refine ⟨a.trans d₂, b.trans (u₂.trans u₁), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨fun m => has_gone (f := (·.attempts)) (g := g₁) nd (fun _ => rfl) (h x hx).1 (u₂.attempts _ (b.attempts _ m)),
        fun m => has_gone (f := (·.kits)) (g := g₂) (s := s₁) (d₁ ▸ nd) (fun _ => rfl) (d₁ ▸ (h x hx).2) (b.kits _ m)⟩
    · exact c x hx

end Refine.FrazilLarge.Holder.Rule
