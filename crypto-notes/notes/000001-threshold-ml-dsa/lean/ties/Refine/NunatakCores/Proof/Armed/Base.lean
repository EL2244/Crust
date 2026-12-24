import Refine.NunatakCores.Statement.Armed
/-! # Lists of known items -/
noncomputable section
namespace Refine.NunatakCores.Proof.Armed
open Aeneas Aeneas.Std Rust nunatak_cores Classical
open nunatak_cores.coordinator (Coordinator)
open Common (Bytes)

theorem out_perm {α : Type} (l : List α) (i : ℕ) (h : i < l.length) : (out l i).Perm (l.eraseIdx i) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m, x, rfl⟩
  · simp at h
  · simp only [List.concat_eq_append] at *
    have e : out (m ++ [x]) i = ((m ++ [x]).set i x).dropLast := by simp [out]
    rw [e]
    by_cases hi : i < m.length
    · rw [List.set_append_left _ _ hi, List.dropLast_concat, List.eraseIdx_append_of_lt_length hi]
      exact (List.set_perm_cons_eraseIdx hi x).trans (List.perm_append_singleton x _).symm
    · have : i = m.length := by simp at h; omega
      subst this
      simp [List.eraseIdx_append_of_length_le]

theorem same_of_id {l : List Known} (hn : (l.map (·.id)).Nodup) {a b : Known} (ha : a ∈ l) (hb : b ∈ l) (e : a.id = b.id) : a = b :=
  List.inj_on_of_nodup_map hn ha hb e

theorem placeOf_some {l : List Known} {x : Ident} {i : ℕ} (h : placeOf l x = some i) : ∃ k, l[i]? = some k ∧ k.id = x := by
  have := List.mem_of_getLast? h
  simpa using (List.mem_filter.1 this).2

theorem placeOf_none {l : List Known} {x : Ident} (h : placeOf l x = none) : ∀ k ∈ l, k.id ≠ x := by
  intro k hk e
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  have := List.getLast?_eq_none_iff.1 h
  have := List.filter_eq_nil_iff.1 this i (by simpa using hi)
  simp [hi, e] at this

/-- Erasing the place of a name leaves the items with other names. -/
theorem out_mem {l : List Known} (hn : (l.map (·.id)).Nodup) {i : ℕ} {k : Known} (hk : l[i]? = some k) :
    ((out l i).map (·.id)).Nodup ∧ ∀ h, h ∈ out l i ↔ h ∈ l ∧ h.id ≠ k.id := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  have p := out_perm l i hi
  have q : l.Perm (l[i] :: l.eraseIdx i) := (List.getElem_cons_eraseIdx_perm hi).symm
  have hn' := (q.map (·.id)).nodup_iff.1 hn
  simp only [List.map_cons, List.nodup_cons] at hn'
  refine ⟨(p.map _).nodup_iff.2 hn'.2, fun h => ?_⟩
  rw [p.mem_iff, q.mem_iff, List.mem_cons]
  constructor
  · intro m
    exact ⟨.inr m, fun e => hn'.1 (e ▸ List.mem_map_of_mem m)⟩
  · rintro ⟨rfl | m, e⟩
    · exact absurd rfl e
    · exact m

/-- l' is l without the item named x. -/
def Without (l l' : List Known) (x : Ident) : Prop := (l'.map (·.id)).Nodup ∧ ∀ h, h ∈ l' ↔ h ∈ l ∧ h.id ≠ x

theorem spend_spec (b : Board) (hn : b.ids.Nodup) (x : Ident) (g : Bytes) : ∃ l s g', b.spend x g = ({ b with items := l, spent := s }, g') ∧
    Without b.items l x ∧ ∀ h ∈ b.items, h.id = x → s = b.spent ++ [x] ∧ g' = h.g := by
  unfold Board.spend
  cases e : placeOf b.items x with
  | none =>
    exact ⟨b.items, b.spent, g, by simp, ⟨hn, fun h => ⟨fun m => ⟨m, placeOf_none e h m⟩, fun m => m.1⟩⟩,
      fun h m i => absurd i (placeOf_none e h m)⟩
  | some i =>
    obtain ⟨k, hk, rfl⟩ := placeOf_some e
    refine ⟨out b.items i, b.spent ++ [k.id], k.g, by simp [hk], out_mem hn hk, fun h m i => ?_⟩
    exact ⟨rfl, by rw [same_of_id hn m (List.mem_of_getElem? hk) i]⟩

theorem drop_spec (b : Board) (hn : b.ids.Nodup) (x : Ident) : ∃ l d, b.drop x = { b with items := l, dropped := d } ∧ Without b.items l x := by
  unfold Board.drop
  cases e : placeOf b.items x with
  | none => exact ⟨b.items, b.dropped, by simp, hn, fun h => ⟨fun m => ⟨m, placeOf_none e h m⟩, fun m => m.1⟩⟩
  | some i =>
    obtain ⟨k, hk, rfl⟩ := placeOf_some e
    exact ⟨out b.items i, b.dropped ++ [k.id], by simp [hk], out_mem hn hk⟩

theorem drops_spec (names : List Ident) (b : Board) (hn : b.ids.Nodup) : ∃ l d, names.foldl Board.drop b = { b with items := l, dropped := d } ∧
    (l.map (·.id)).Nodup ∧ ∀ h, h ∈ l ↔ h ∈ b.items ∧ h.id ∉ names := by
  induction names generalizing b with
  | nil => exact ⟨b.items, b.dropped, rfl, hn, by simp⟩
  | cons x names ih =>
    obtain ⟨l, d, e, n, m⟩ := drop_spec b hn x
    obtain ⟨l', d', e', n', m'⟩ := ih { b with items := l, dropped := d } n
    refine ⟨l', d', by rw [List.foldl_cons, e, e'], n', fun h => ?_⟩
    rw [m', m]; simp [and_assoc]

theorem sweep_spec (n i : ℕ) (b : Board) (hn : b.ids.Nodup) : ∃ l d, Board.sweep n i b = { b with items := l, dropped := d } ∧
    (l.map (·.id)).Nodup ∧ (∀ h ∈ l, h ∈ b.items) ∧ ∀ h ∈ b.items, h.state ≠ .locked → h ∈ l := by
  induction n generalizing i b with
  | zero => exact ⟨b.items, b.dropped, rfl, hn, fun _ m => m, fun _ m _ => m⟩
  | succ n ih =>
    unfold Board.sweep
    split
    · rename_i k e
      obtain ⟨hk, hs⟩ := Option.filter_eq_some_iff.1 e
      obtain ⟨o, m⟩ := out_mem hn hk
      obtain ⟨l, d, e', n', a, c⟩ := ih i { b with items := out b.items i, dropped := b.dropped ++ [k.id] } o
      refine ⟨l, d, e', n', fun h x => ((m h).1 (a h x)).1, fun h x s => c h ((m h).2 ⟨x, fun i => s ?_⟩) s⟩
      rw [same_of_id hn x (List.mem_of_getElem? hk) i]; simpa using hs
    · exact ih _ b hn

/-- The items after close. -/
def freed (l : List Known) (y : Ident) : List Known := l.map fun h => if h.state = .bound y then { h with state := .free } else h
theorem freed_ids (l : List Known) (y : Ident) : (freed l y).map (·.id) = l.map (·.id) := by
  simp only [freed, List.map_map]; congr 1; funext h; simp only [Function.comp]; split <;> rfl
theorem freed_keeps {l : List Known} {y : Ident} {h : Known} (m : h ∈ l) (s : h.state ≠ .bound y) : h ∈ freed l y :=
  List.mem_map.2 ⟨h, m, by simp [s]⟩
theorem freed_from {l : List Known} {y : Ident} {h : Known} (m : h ∈ freed l y) :
    ∃ k ∈ l, h.id = k.id ∧ h.part = k.part ∧ h.g = k.g ∧ ∀ z, h.state = .bound z → k.state = .bound z := by
  obtain ⟨k, mk, rfl⟩ := List.mem_map.1 m
  refine ⟨k, mk, ?_⟩
  split <;> simp

/-- A tracked board stays tracked if the items change in this way, and fewer attempts are pending. -/
theorem change {c : Coordinator} {b b' : Board} (T : Tracked c b) (hn : b'.ids.Nodup)
    (back : ∀ h ∈ b'.items, ∃ k ∈ b.items, h.id = k.id ∧ h.part = k.part ∧ h.g = k.g ∧ ∀ z, h.state = .bound z → k.state = .bound z)
    (sub : b'.pending.Subperm b.pending)
    (bound : ∀ h ∈ b.items, ∀ a ∈ b'.pending, h.state = .bound a.1.key → h ∈ b'.items)
    (flights : ∀ f ∈ b'.flights, c.group.profile.stages.val < f.sent → Rounding f.g)
    (work : ∀ w ∈ b'.work, ∃ w' ∈ b.work, w'.order = w.order ∧ ∀ h ∈ b.items, h.state = .locked → h ∈ b'.items)
    (ended : ∀ e ∈ b'.ended, e ∈ b.ended) : Follows c b b' := by
  refine ⟨⟨⟨hn, ?_⟩, fun a ha i hi hs => ?_, ⟨fun h m p => ?_, flights⟩, fun w hw => ?_, fun e he h m x y s => ?_⟩, fun x m => ?_⟩
  · obtain ⟨l, p, s⟩ := sub
    exact (p.map _).nodup_iff.1 ((s.map _).nodup T.apart.2)
  · obtain ⟨h, m, x⟩ := T.finds a (sub.subset ha) i hi hs
    exact ⟨h, bound h m a ha x.2.2, x⟩
  · obtain ⟨k, mk, -, e, e', -⟩ := back h m
    rw [e']; exact T.nonces.1 k mk (e ▸ p)
  · obtain ⟨w', hw', e, keep⟩ := work w hw
    obtain ⟨p, q, r⟩ := T.work w' hw'
    rw [e] at p q r
    refine ⟨p, q, fun x hx => ?_⟩
    obtain ⟨h, m, y⟩ := r x hx
    exact ⟨h, keep h m y.2.2, y⟩
  · obtain ⟨k, mk, i, -, -, z⟩ := back h m
    exact T.ended e (ended e he) k mk (i ▸ x) y (z y s)
  · obtain ⟨h, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨k, mk, i, -⟩ := back h m'
    exact List.mem_map.2 ⟨k, mk, i.symm⟩

theorem Follows.trans {c : Coordinator} {a b d : Board} (x : Follows c a b) (y : Follows c b d) : Follows c a d := ⟨y.1, fun _ m => x.2 (y.2 m)⟩
theorem refl {c : Coordinator} {b : Board} (T : Tracked c b) : Follows c b b := ⟨T, fun _ m => m⟩

/-- The same items, and fewer attempts. -/
theorem fewer {c : Coordinator} {b b' : Board} (T : Tracked c b) (items : b'.items = b.items) (sub : b'.pending.Subperm b.pending)
    (flights : ∀ f ∈ b'.flights, c.group.profile.stages.val < f.sent → Rounding f.g)
    (work : ∀ w ∈ b'.work, ∃ w' ∈ b.work, w'.order = w.order) (ended : ∀ e ∈ b'.ended, e ∈ b.ended) : Follows c b b' :=
  change T (by simpa [Board.ids, items] using T.apart.1) (fun h m => ⟨h, items ▸ m, rfl, rfl, rfl, fun _ x => x⟩) sub
    (fun h m _ _ _ => items ▸ m) flights (fun w hw => let ⟨w', a, e⟩ := work w hw; ⟨w', a, e, fun h m _ => items ▸ m⟩) ended

/-- Fields that the invariant does not read. -/
theorem unread {c : Coordinator} {b b' : Board} (T : Tracked c b) (items : b'.items = b.items) (ready : b'.ready = b.ready)
    (current : b'.current = b.current) (ahead : b'.ahead = b.ahead) (work : b'.work = b.work) (ended : b'.ended = b.ended) : Follows c b b' :=
  have e : b'.flights = b.flights := by simp [Board.flights, current, ahead]
  fewer T items (by simp [Board.pending, e, ready, List.Subperm.refl]) (e ▸ T.nonces.2) (fun w hw => ⟨w, work ▸ hw, rfl⟩) (fun _ h => ended ▸ h)

theorem still {c : Coordinator} {b b' : Board} (T : Tracked c b) (items : b'.items = b.items) (ready : b'.ready = b.ready)
    (current : b'.current = b.current) (ahead : b'.ahead = b.ahead) (work : b'.work = b.work) (ended : b'.ended = b.ended) : Tracked c b' :=
  (unread T items ready current ahead work ended).1
theorem fewer' {c : Coordinator} {b b' : Board} (T : Tracked c b) (items : b'.items = b.items) (sub : b'.pending.Subperm b.pending)
    (flights : ∀ f ∈ b'.flights, c.group.profile.stages.val < f.sent → Rounding f.g)
    (work : ∀ w ∈ b'.work, ∃ w' ∈ b.work, w'.order = w.order) (ended : ∀ e ∈ b'.ended, e ∈ b.ended) : Tracked c b' :=
  (fewer T items sub flights work ended).1
/-- Follows reads the names of the first board alone. -/
theorem via {c : Coordinator} {b d : Board} (a : Board) (F : Follows c a d) (e : a.items = b.items) : Follows c b d :=
  ⟨F.1, by simpa [Board.ids, e] using F.2⟩

/-- An attempt that is not pending may be closed. -/
theorem close {c : Coordinator} {b : Board} (T : Tracked c b) (f : Live) (h : ∀ a ∈ b.pending, a.1.key ≠ f.of.key) : Follows c b (b.close f) :=
  change T (by have := freed_ids b.items f.of.key; simp only [Board.ids, Board.close]; exact this ▸ T.apart.1) (fun _ m => freed_from m)
    (List.Subperm.refl _) (fun k m a ha s => freed_keeps m (by rw [s]; simpa using h a ha)) T.nonces.2
    (fun w hw => ⟨w, hw, rfl, fun k m s => freed_keeps m (by simp [s])⟩) fun _ e => e

end Refine.NunatakCores.Proof.Armed
