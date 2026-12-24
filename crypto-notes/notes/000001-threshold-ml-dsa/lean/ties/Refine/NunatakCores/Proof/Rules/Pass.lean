import Refine.NunatakCores.Proof.Rules.Steps
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open Common (Bytes)

namespace Memory
variable {φ : Type} {m m' m'' : Memory φ}
theorem bind_cases (m : Memory φ) (x key : Ident) (d : Prop) : (m.bind x key d = (m, False)) ∨
    ∃ i h, m.find x = some i ∧ m.items[i]? = some h ∧ h.id = x ∧ h.state = .locked ∧
      m.bind x key d = (if d then m.erase i else m.put i (.bound key), True) := by
  unfold bind
  cases e : (m.find x).filter fun i => ∃ h ∈ m.items[i]?, h.state = .locked with
  | none => left; rfl
  | some i =>
    right
    obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨h, hh, hs⟩ : ∃ h ∈ m.items[i]?, h.state = .locked := by simpa using e2
    obtain ⟨k, hk, hx⟩ := find_some e1
    obtain rfl : k = h := by simpa [Option.mem_def.1 hh] using (Option.mem_def.1 hk).symm
    exact ⟨i, k, e1, hk, hx, hs, rfl⟩

/-- How a pass changes items. An item keeps its state, becomes free, or was locked and is bound to a key that names it. -/
structure Binds (N : Ident → Ident → Prop) (m m' : Memory φ) : Prop where
  items : ∀ h' ∈ m'.items, ∃ h ∈ m.items, h'.id = h.id ∧ h'.item = h.item ∧
    (h'.state = h.state ∨ h'.state = .free ∨ h.state = .locked ∧ ∃ key, N key h.id ∧ h'.state = .bound key)
  names : m'.names.Subperm m.names
variable {N : Ident → Ident → Prop}
theorem Binds.refl (m : Memory φ) : Binds N m m := ⟨fun h hh => ⟨h, hh, rfl, rfl, .inl rfl⟩, .refl _⟩
theorem Binds.trans (a : Binds N m m') (b : Binds N m' m'') : Binds N m m'' := by
  refine ⟨fun h hh => ?_, b.names.trans a.names⟩
  obtain ⟨h1, m1, e1, e2, e3⟩ := b.items h hh
  obtain ⟨h2, m2, f1, f2, f3⟩ := a.items h1 m1
  refine ⟨h2, m2, e1.trans f1, e2.trans f2, ?_⟩
  rcases e3 with e3 | e3 | ⟨e3, key, e4, e5⟩
  · rw [e3]; exact f3
  · exact .inr (.inl e3)
  · rcases f3 with f3 | f3 | ⟨-, _, -, f3⟩
    · exact .inr (.inr ⟨f3 ▸ e3, key, f1 ▸ e4, e5⟩)
    · rw [e3] at f3; cases f3
    · rw [e3] at f3; cases f3
theorem Below.binds (a : Below (· = .free) m m') : Binds N m m' :=
  ⟨fun h hh => (a.items h hh).imp fun _ y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.imp_right .inl⟩, a.names⟩
theorem bind_binds (m : Memory φ) {x key : Ident} (d : Prop) (hN : N key x) : Binds N m (m.bind x key d).1 := by
  rcases m.bind_cases x key d with e | ⟨i, h, -, hi, rfl, hs, e⟩ <;> rw [e]
  · exact .refl m
  · dsimp only
    split
    · exact (erase_below m i).binds
    · refine ⟨fun k hk => ?_, by rw [put_names]⟩
      rcases mem_put hk with c | ⟨u, hu, e'⟩
      · exact ⟨k, c, rfl, rfl, .inl rfl⟩
      · obtain rfl : u = h := by simpa [hi] using (Option.mem_def.1 hu).symm
        subst e'
        exact ⟨u, List.mem_of_getElem? hi, rfl, rfl, .inr (.inr ⟨hs, key, hN, rfl⟩)⟩
theorem bind_attempts (m : Memory φ) (x key : Ident) (d : Prop) : (m.bind x key d).1.attempts = m.attempts := by
  rcases m.bind_cases x key d with e | ⟨i, h, -, hi, rfl, hs, e⟩ <;> rw [e]
  dsimp only
  split <;> rfl
/-- An item that is not locked stays. -/
theorem bind_keeps (m : Memory φ) (x key : Ident) (d : Prop) {k : Kept} (hk : k ∈ m.items) (hs : k.state ≠ .locked) :
    k ∈ (m.bind x key d).1.items := by
  rcases m.bind_cases x key d with e | ⟨i, h, -, hi, rfl, hl, e⟩ <;> rw [e]
  · exact hk
  · have hne : k ≠ h := fun c => hs (c ▸ hl)
    dsimp only
    split
    · exact mem_out_of_ne hi hk hne
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
      refine List.mem_of_getElem? (i := j) ?_
      have : i ≠ j := fun c => hne (by subst c; simpa [hi] using hj.symm)
      simp [put, hj, this]

/-- The binds of one attempt. -/
def binds (key : Ident) (void : Prop) (l : List (Ident × ℕ)) (r : Memory φ × Prop) : Memory φ × Prop :=
  l.foldl (fun r y => let s := r.1.bind y.1 key (void ∧ 0 < y.2); (s.1, r.2 ∧ s.2)) r
theorem binds_spec (key : Ident) (void : Prop) (l : List (Ident × ℕ)) (hN : ∀ y ∈ l, N key y.1) (r : Memory φ × Prop) :
    Binds N r.1 (binds key void l r).1 ∧ (binds key void l r).1.attempts = r.1.attempts ∧
    (∀ k ∈ r.1.items, k.state ≠ .locked → k ∈ (binds key void l r).1.items) ∧
    ((binds key void l r).2 → r.2 ∧ (¬ void → ∀ y ∈ l, ∃ h ∈ (binds key void l r).1.items, h.id = y.1 ∧ h.state = .bound key)) := by
  induction l generalizing r with
  | nil => exact ⟨.refl _, rfl, fun _ h _ => h, fun h => ⟨h, by simp⟩⟩
  | cons y l ih =>
    obtain ⟨a, b, c, d⟩ := ih (fun z hz => hN z (List.mem_cons_of_mem _ hz))
      ((r.1.bind y.1 key (void ∧ 0 < y.2)).1, r.2 ∧ (r.1.bind y.1 key (void ∧ 0 < y.2)).2)
    refine ⟨(bind_binds r.1 _ (hN y List.mem_cons_self)).trans a, b.trans (bind_attempts ..),
      fun k hk hs => c k (bind_keeps _ _ _ _ hk hs) hs, fun h => ⟨(d h).1.1, fun hv z hz => ?_⟩⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · have t := (d h).1.2
      rcases r.1.bind_cases z.1 key (void ∧ 0 < z.2) with e | ⟨i, k, -, hi, hx, hl, e⟩
      · rw [e] at t; exact t.elim
      · refine ⟨{ k with state := .bound key }, c _ ?_ (by simp), hx, rfl⟩
        rw [e, if_neg fun x => hv x.1]
        exact List.mem_of_getElem? (i := i) (by simp [put, hi])
    · exact (d h).2 hv z hz

/-- The attempt that a pass opens. -/
def fresh (o : items.Order) (g : Bytes) (x : items.Attempt × ℕ) : Opened φ :=
  ⟨(g, x.2), o.signers.val, o.approvers.val, none, namesOf o g x.2, x.1, none⟩
theorem ready_eq (o : items.Order) (g : Bytes) (m : Memory φ) (x : items.Attempt × ℕ) :
    let r := binds (g, x.2) x.1.void (namesOf o g x.2).zipIdx (m, ¬ x.1.void)
    ready o g m x = if r.2 then ⟨r.1.items, m.attempts ++ [fresh o g x]⟩ else ⟨r.1.items.map (Kept.freed (.bound (g, x.2))), m.attempts⟩ := by
  intro r
  have e : r.1.attempts = m.attempts := (binds_spec (N := fun _ _ => True) _ _ _ (fun _ _ => trivial) _).2.1
  change (if r.2 then (⟨r.1.items, r.1.attempts ++ [fresh o g x]⟩ : Memory φ)
    else Memory.close ⟨r.1.items, r.1.attempts ++ [fresh o g x]⟩ r.1.attempts.length) = _
  rw [close_eq (a := fresh o g x) (by simp), out_concat, List.set_eq_of_length_le le_rfl, e]
  rfl
/-- The key names attempt k of the batch, and x is one of its items. -/
def Names (o : items.Order) (g : Bytes) (n : ℕ) (key x : Ident) : Prop := key.1 = g ∧ key.2 < n ∧ x ∈ namesOf o g key.2
theorem ready_spec (o : items.Order) (g : Bytes) {n : ℕ} (m : Memory φ) (x : items.Attempt × ℕ) (hx : x.2 < n) :
    Binds (Names o g n) m (ready o g m x) ∧
    (∀ k ∈ m.items, k.state ≠ .locked → k.state ≠ .bound (g, x.2) → k ∈ (ready o g m x).items) ∧
    ((ready o g m x).attempts = m.attempts ∨ (ready o g m x).attempts = m.attempts ++ [fresh o g x] ∧ x.1.void = false ∧
      ∀ y ∈ namesOf o g x.2, ∃ h ∈ (ready o g m x).items, h.id = y ∧ h.state = .bound (g, x.2)) := by
  obtain ⟨a, -, c, d⟩ := binds_spec (N := Names o g n) (g, x.2) x.1.void (namesOf o g x.2).zipIdx
    (fun y hy => ⟨rfl, hx, List.fst_mem_of_mem_zipIdx hy⟩) (m, ¬ x.1.void)
  rw [ready_eq]
  split
  · rename_i h
    refine ⟨⟨a.items, a.names⟩, fun k hk hs _ => c k hk hs, .inr ⟨rfl, by simpa using (d h).1, fun y hy => ?_⟩⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    exact (d h).2 (d h).1 (y, i) (by simpa [List.mem_zipIdx_iff_getElem?] using hi)
  · refine ⟨a.trans ⟨(freed_below _ _ (.refl _)).binds.items, (freed_below _ (.bound (g, x.2)) (.refl _)).names⟩,
      fun k hk hs hb => List.mem_map.2 ⟨k, c k hk hs, Kept.freed_of_ne hb⟩, .inl rfl⟩
theorem readies_spec (o : items.Order) (g : Bytes) {n : ℕ} (l : List (items.Attempt × ℕ)) (hl : ∀ x ∈ l, x.2 < n) (m : Memory φ) :
    Binds (Names o g n) m (l.foldl (ready o g) m) ∧
    (∀ k ∈ m.items, k.state ≠ .locked → (∀ x ∈ l, k.state ≠ .bound (g, x.2)) → k ∈ (l.foldl (ready o g) m).items) ∧
    ∃ l' : List (items.Attempt × ℕ), l'.Sublist l ∧ (l.foldl (ready o g) m).attempts = m.attempts ++ l'.map (fresh o g) ∧ ((l.map (·.2)).Nodup →
      ∀ x ∈ l', x.1.void = false ∧ ∀ y ∈ namesOf o g x.2, ∃ h ∈ (l.foldl (ready o g) m).items, h.id = y ∧ h.state = .bound (g, x.2)) := by
  induction l generalizing m with
  | nil => exact ⟨.refl _, fun _ h _ _ => h, [], .refl _, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨a, b, c⟩ := ready_spec o g m x (hl x List.mem_cons_self)
    obtain ⟨a', b', l', s, e, c'⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (ready o g m x)
    refine ⟨a.trans a', fun k hk hs hb => b' k (b k hk hs (hb x List.mem_cons_self)) hs fun y hy => hb y (List.mem_cons_of_mem _ hy), ?_⟩
    rcases c with c | ⟨c, v, w⟩
    · exact ⟨l', s.cons _, c ▸ e, fun hn => c' (List.nodup_cons.1 hn).2⟩
    · refine ⟨x :: l', s.cons_cons _, by rw [List.foldl_cons, e, c]; simp, fun hn y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · refine ⟨v, fun z hz => ?_⟩
        obtain ⟨h, hh, e1, e2⟩ := w z hz
        refine ⟨h, b' h hh (by simp [e2]) fun u hu c => (List.nodup_cons.1 hn).1 ?_, e1, e2⟩
        rw [e2] at c
        exact List.mem_map.2 ⟨u, hu, by simpa using c.symm⟩
      · exact c' (List.nodup_cons.1 hn).2 y hy

/-- The items that a pass brings. -/
def brought (made : items.Made) : List Kept := made.items.val.reverse.map fun x => ⟨(bytes made.digest.val, x.1.val), x.2, .locked⟩
theorem pass_spec (m : Memory φ) (o : items.Order) (made : items.Made) :
    Binds (Names o (bytes made.digest.val) made.attempts.val.length) ⟨m.items ++ brought made, m.attempts⟩ (m.pass o made) ∧
    (∀ h ∈ (m.pass o made).items, h.state ≠ .locked) ∧
    ∃ l' : List (items.Attempt × ℕ), l'.Sublist made.attempts.val.zipIdx.reverse ∧
      (m.pass o made).attempts = m.attempts ++ l'.map (fresh o (bytes made.digest.val)) ∧ ∀ x ∈ l', x.1.void = false ∧
        ∀ y ∈ namesOf o (bytes made.digest.val) x.2, ∃ h ∈ (m.pass o made).items, h.id = y ∧ h.state = .bound (bytes made.digest.val, x.2) := by
  obtain ⟨a, -, l', s, e, c⟩ := readies_spec o (bytes made.digest.val) (n := made.attempts.val.length) made.attempts.val.zipIdx.reverse
    (fun x hx => by simpa using List.snd_lt_of_mem_zipIdx (List.mem_reverse.1 hx)) (⟨m.items ++ brought made, m.attempts⟩ : Memory φ)
  refine ⟨a.trans (freed_below _ _ (.refl _)).binds, fun h hh => ?_, l', s, e, fun x hx => ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hh
    rw [Kept.freed_state]
    split
    · simp
    · assumption
  · obtain ⟨v, w⟩ := c (by rw [List.map_reverse, List.nodup_reverse, List.zipIdx_map_snd]; exact List.nodup_range') x hx
    refine ⟨v, fun y hy => ?_⟩
    obtain ⟨h, hh, e1, e2⟩ := w y hy
    exact ⟨h, List.mem_map.2 ⟨h, hh, Kept.freed_of_ne (by simp [e2])⟩, e1, e2⟩
/-- Each item after a pass was held or is new. It keeps its state, is free, or was locked and is bound to a new attempt that names it. -/
theorem pass_items (m : Memory φ) (o : items.Order) (made : items.Made) : ∀ h' ∈ (m.pass o made).items,
    ∃ h, (h ∈ m.items ∨ ∃ x ∈ made.items.val, h = ⟨(bytes made.digest.val, x.1.val), x.2, .locked⟩) ∧ h'.id = h.id ∧ h'.item = h.item ∧
      (h'.state = h.state ∨ h'.state = .free ∨ h.state = .locked ∧ ∃ k < made.attempts.val.length,
        h.id ∈ namesOf o (bytes made.digest.val) k ∧ h'.state = .bound (bytes made.digest.val, k)) := by
  intro h' hh
  obtain ⟨h, a, b, c, d⟩ := (pass_spec m o made).1.items h' hh
  refine ⟨h, (List.mem_append.1 a).imp_right fun a => ?_, b, c, d.imp_right (.imp_right fun ⟨s, key, ⟨k1, k2, k3⟩, e⟩ => ⟨s, key.2, k2, k3, ?_⟩)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 a
    exact ⟨x, List.mem_reverse.1 hx, rfl⟩
  · rw [e, ← k1]
/-- Each attempt after a pass was open, or is new and ready. -/
theorem pass_attempts (m : Memory φ) (o : items.Order) (made : items.Made) : ∀ a ∈ (m.pass o made).attempts,
    a ∈ m.attempts ∨ ∃ x ∈ made.attempts.val.zipIdx, a = fresh o (bytes made.digest.val) x := by
  intro a ha
  obtain ⟨-, -, l', s, e, -⟩ := pass_spec m o made
  rw [e] at ha
  refine (List.mem_append.1 ha).imp_right fun c => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 c
  exact ⟨x, List.mem_reverse.1 (s.subset hx), rfl⟩
end Memory

end Refine.NunatakCores
