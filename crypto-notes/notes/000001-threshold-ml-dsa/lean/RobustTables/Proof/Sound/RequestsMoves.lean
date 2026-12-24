import RobustTables.Proof.Sound.RequestsBook

/-! # Progress: one honest signer under List, a later request, a showing and a close -/
noncomputable section
namespace RobustTables.Sound.Requests
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {F : X.Front} {W W' : X.Held} {V : Vault p}
  {t : X.State} {j : p.Party}

/-- What a move of `j` on the list `l` leaves alone. -/
structure Touch (l : Listing p) (j : p.Party) (W W' : X.Held) : Prop where
  named : W'.desk.named = W.desk.named
  key : W'.desk.book.key = W.desk.book.key
  made : W'.desk.book.made = W.desk.book.made
  committed : W'.desk.committed = W.desk.committed
  tries : W'.desk.book.tries = W.desk.book.tries
  took : W'.desk.book.took = W.desk.book.took
  answered : W'.answered = W.answered
  mark : ∀ i ≠ j, W'.desk.book.mark i = W.desk.book.mark i
  lists : ∀ i ≠ j, W'.desk.book.lists i = W.desk.book.lists i
  seen : ∀ i ≠ j, W'.seen i = W.seen i
  holds : W.holds ⊆ W'.holds
  free : ∀ y, y ∉ .coin l.coin :: l.items → W.desk.book.mark j y = some .free → W'.desk.book.mark j y = some .free
theorem Touch.beside {l : Listing p} (h : Touch l j W W') (hj : j ∈ l.signers) (N : X.Net Z.σ) : Beside Z l (N, F, W, V) (N, F, W', V) where
  front := rfl
  vault := ⟨_, rfl, fun _ _ h => h⟩
  fixed := rfl
  roots := rfl
  named := h.named
  key := h.key
  made := h.made
  committed := h.committed
  tries := h.tries
  took := h.took
  free i y c e := by
    by_cases e' : i = j
    · subst e'; exact h.free y (c.resolve_left (· hj)) e
    · exact (congrFun (h.mark i e') y).trans e
  answered i n _ := by show W'.answered i n = W.answered i n; rw [h.answered]
/-- The list is open and held at `j`. -/
def At (v : View p) (chals : List Chal) (W : X.Held) (j : p.Party) : Prop :=
  (W.seen j v.list.coin = some ⟨v, chals, done v⟩ ∧ (j, v.list.coin) ∈ W.holds ∧ W.answered j v.list.coin = none) ∧
  W.desk.book.lists j v.list.coin = some ⟨v, chals, done v⟩ ∧
  (∀ x ∈ v.list.positions, W.desk.book.mark j (.attempt x.attempt) = some (.listed v.list.coin)) ∧
  ∀ x ∈ v.list.positions.drop chals.length, W.desk.book.mark j (.kit x.kit) = some (.listed v.list.coin)
theorem Touch.at {l : Listing p} (h : Touch l j W W') {i : p.Party} (hi : i ≠ j) {v chals} (a : At v chals W i) : At v chals W' i := by
  simp only [At, h.seen i hi, h.lists i hi, h.mark i hi, h.answered]
  exact ⟨⟨a.1.1, h.holds a.1.2.1, a.1.2.2⟩, a.2⟩
theorem attempt_mem {l : Listing p} {x} (h : x ∈ l.positions) : Item.attempt x.attempt ∈ l.items := List.mem_flatMap.2 ⟨x, h, by simp⟩
theorem kit_mem {l : Listing p} {x} (h : x ∈ l.positions) : Item.kit x.kit ∈ l.items := List.mem_flatMap.2 ⟨x, h, by simp⟩

theorem list_move {l : Listing p} {a} (k : W.desk.book.key = some key.pub) (pre : p.preparers = univ) (f : Formed X l) (hj : j ∈ l.signers)
    (free : ∀ y ∈ .coin l.coin :: l.items, W.desk.book.mark j y = some .free) (took : ∀ x ∈ l.positions, W.desk.book.took j x.attempt = x.commit)
    (ans : W.answered j l.coin = none) (h : Plays C C' Q key g ((Round.list l).honest j) (F, W, V) a t) :
    ∃ W', t = (F, W', V) ∧ Touch l j W W' ∧ At { list := l } [] W' j ∧ a = some (paddedAt C C' key g W.desk V 0 [] j (.list l)) := by
  obtain ⟨F', W', V'⟩ := t
  obtain ⟨r, h₀, rfl⟩ := path_map.1 h
  clear h
  obtain ⟨rfl, h⟩ := (plays_late (x := .call (.list j l) fun _ => {}) (by simp) (by simp)).1 h₀
  obtain ⟨a, B, V'', e, h⟩ := (mem_step_call (x := .list j l) ⟨trivial, f.makers⟩).1 h
  obtain ⟨rfl, ⟨x, rfl⟩, rc, sg, rfl⟩ := book_list k pre f hj free took e
  obtain ⟨u, hu, h⟩ : ∃ u ∈ _, _ := h
  cases h
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => update_of_ne hi .., fun i hi => update_of_ne hi .., fun i hi => ?_,
    Set.subset_union_left, fun y hy e => ?_⟩, ⟨⟨?_, .inr rfl, ans⟩, ?_, fun x hx => ?_, fun x hx => ?_⟩, congrArg some (send_list hu)⟩
  · funext c; exact if_neg fun e => hi (by simpa [listOf, eq_comm] using (Prod.mk.inj (Option.some.inj e.2)).1)
  · simp only [List.mem_cons, not_or] at hy
    simp only [Core.note, Desk.note, listed, Book.send, Book.setMarks, update_self, if_neg hy.1, if_neg hy.2, e]
  · simp [Core.note, Desk.note, listed, Book.send, listOf, done]
  · simp [Core.note, Desk.note, listed, Book.send, done]
  · simp [Core.note, Desk.note, listed, Book.send, Book.setMarks, attempt_mem hx]
  · simp [Core.note, Desk.note, listed, Book.send, Book.setMarks, kit_mem (List.mem_of_mem_drop hx)]

theorem kit_apart {l : Listing p} (nd : l.items.Nodup) {n : ℕ} {x y} (hx : x ∈ l.positions.take n) (hy : y ∈ l.positions.drop n) : x.kit ≠ y.kit := fun e => by
  have := nd
  rw [Listing.items, ← List.take_append_drop n l.positions, List.flatMap_append, List.nodup_append] at this
  exact this.2.2 (.kit x.kit) (List.mem_flatMap.2 ⟨x, hx, by simp⟩) (.kit y.kit) (List.mem_flatMap.2 ⟨y, hy, by simp⟩) (by rw [e])
theorem step_move {v : View p} {chals more : List Chal} {toss D a} (k : W.desk.book.key = some key.pub) (f : Formed X v.list) (o : At v chals W j)
    (ht : v.steps ≠ [] → v.toss = toss) (hD : D.length + done v = chals.length) (hl : chals.length = (v.steps.map (·.2)).sum)
    (len : chals.length + more.length ≤ v.list.positions.length) (pos : 0 < D.length + more.length)
    (pk : ∀ k < more.length, PickAt key g V v.list toss (chals.length + k) (more.getD k 0))
    (h : Plays C C' Q key g ((Round.step v.list.coin toss D more.length).honest j) (F, W, V) a t) :
    let v' : View p := ⟨v.list, toss, v.steps ++ [(D, more.length)]⟩
    ∃ W', t = (F, W', V) ∧ Touch v.list j W W' ∧ At v' (chals ++ more) W' j ∧ ∃ m, a = some m ∧ Stepped C C' key g W.desk V v' (chals ++ more) j m := by
  intro v'
  have dn : done v' = chals.length := by simp [v', done, hl]
  obtain ⟨F', W', V'⟩ := t
  obtain ⟨r, h₀, rfl⟩ := path_map.1 h
  clear h
  obtain ⟨rfl, h⟩ := (plays_late (x := .call (.step j v.list.coin toss D more.length) fun _ => {}) (by simp) (by simp)).1 h₀
  obtain ⟨a, B, V'', e, h⟩ := (mem_step_call (x := .step j v.list.coin toss D more.length) ⟨trivial, trivial⟩).1 h
  obtain ⟨rfl, ⟨x, rfl⟩, rc, rfl⟩ := book_step k o.2.1 ht hD len pos pk e
  simp only [Core.note, Desk.note, stepped, Book.send, update_self, Option.map_some] at h
  obtain ⟨u, hu, h⟩ := h
  cases h
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => update_of_ne hi .., fun i hi => update_of_ne hi .., fun i hi => ?_,
    Set.subset_union_left, fun y hy e => ?_⟩, ⟨⟨?_, .inr rfl, o.1.2.2⟩, ?_, fun x hx => ?_, fun x hx => ?_⟩, _, rfl, ?_⟩
  · funext c; exact if_neg fun e => hi (by simpa [listOf, eq_comm] using (Prod.mk.inj (Option.some.inj e.2)).1)
  · simp only [Book.setMarks, update_self]
    rw [if_neg, e]
    rintro ⟨x, hx, rfl⟩
    exact hy (List.mem_cons_of_mem _ (kit_mem (List.mem_of_mem_drop (List.mem_of_mem_take hx))))
  · simp [listOf, dn, v']
  · simp [dn, v']
  · simpa [Book.setMarks] using o.2.2.1 x hx
  · simp only [Book.setMarks, update_self]
    rw [List.length_append] at hx
    rw [if_neg, o.2.2.2 x (by rw [← List.drop_drop] at hx; exact List.mem_of_mem_drop hx)]
    rintro ⟨y, hy, e⟩
    refine kit_apart f.nodup (n := chals.length + more.length) (x := y) ?_ hx (Item.kit.inj e).symm
    rw [List.take_add]; exact List.mem_append_right _ hy
  · obtain ⟨a, b, c⟩ := send_step hu
    exact ⟨a, b, c⟩

theorem leave_touch {l : Listing p} (keep : Item → Prop) {H} (hH : W.holds ⊆ H) :
    let W' : X.Held := { W with desk := { W.desk with book := W.desk.book.leave j l.coin keep }, holds := H }
    Touch l j W W' ∧ ∀ y, W.desk.book.mark j y = some .free → W'.desk.book.mark j y = some .free := by
  have free (y) (e : W.desk.book.mark j y = some .free) : (W.desk.book.leave j l.coin keep).mark j y = some .free := by
    simp [Book.leave, Book.setMarks, Book.In, e]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => update_of_ne hi .., fun i hi => update_of_ne hi .., fun _ _ => rfl, hH, fun y _ => free y⟩, free⟩
theorem Touch.refl (l : Listing p) (j : p.Party) (W : X.Held) : Touch l j W W :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, subset_rfl, fun _ _ h => h⟩
theorem close_move {l : Listing p} (h : Plays C C' Q key g ((Notice.close l.coin).honest j) (F, W, V) () t) :
    ∃ W', t = (F, W', V) ∧ Touch l j W W' ∧ ∀ y, W.desk.book.mark j y = some .free → W'.desk.book.mark j y = some .free := by
  obtain ⟨F', W', V'⟩ := t
  obtain ⟨r, h₀, -⟩ := path_map.1 h
  clear h
  obtain ⟨rfl, h⟩ := (plays_late (x := .call (.close j l.coin) fun _ => {}) (by simp) (by simp)).1 h₀
  obtain ⟨a, B, V'', e, h⟩ := (mem_step_call (x := .close j l.coin) ⟨trivial, trivial⟩).1 h
  have h : _ = _ := h
  have sub : W.holds ⊆ {y ∈ W.holds | Call.close j l.coin ≠ .restart y.1} := fun y hy => ⟨hy, by simp⟩
  have sn : (fun i c => if (none : Option (p.Party × Label p × List Chal)).isSome ∧ listOf (Call.close j l.coin) = some (i, c) then B.lists i c
      else W.seen i c) = W.seen := by simp
  cases h
  cases hk : W.desk.book.key <;> simp only [Book.step, hk, Book.act] at e
  swap
  · obtain ⟨e, rfl⟩ := e
    cases e
    refine ⟨_, rfl, ?_⟩
    simp only [Core.note, Desk.note, sn]
    exact leave_touch _ sub
  · obtain ⟨e, rfl⟩ := e
    cases e
    refine ⟨_, rfl, ?_⟩
    simp only [Core.note, Desk.note, sn]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, sub, fun _ _ h => h⟩, fun _ h => h⟩
/-- The items after position `i` that were not masked are free at `j`. -/
def FreeAt (l : Listing p) (i n : ℕ) (W : X.Held) (j : p.Party) : Prop :=
  (∀ x ∈ l.positions.drop (i + 1), W.desk.book.mark j (.attempt x.attempt) = some .free) ∧ ∀ x ∈ l.positions.drop n, W.desk.book.mark j (.kit x.kit) = some .free
/-- A true showing on an open list, as a move of Frazil on messages. -/
theorem wire_show {v : View p} {chals : List Chal} {i : Fin 16} {k r} (key' : W.desk.book.key ≠ none)
    (o : W.desk.book.lists j v.list.coin = some ⟨v, chals, done v⟩) (hi : i.val < done v) (hk : k = seedOf C' g W.desk v i j true)
    (h : r ∈ (fixed g.wire (Wire.move C C' Q key (.show j v.list.coin i k) (W.desk, V))).support) :
    r.2.1 = { W.desk with book := (W.desk.book.leave j v.list.coin fun y => W.desk.book.mark j y = some (.listed v.list.coin) ∧
      ∃ x ∈ v.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit) } := by
  obtain ⟨pk, hp⟩ := Option.ne_none_iff_exists'.1 key'
  simp only [Wire.move, Desk.kitAt, o, Option.bind_some, if_pos hi, Option.elim_some, mem_fixed_bind, mem_kitKeys, exists_eq_left] at h
  rw [if_pos (by rw [hk]; rfl), mem_fixed_map] at h
  obtain ⟨y, h, rfl⟩ := h
  rw [mem_booked] at h
  simp only [Book.step, hp, Book.act, o, path_pure] at h
  rw [h.1, if_pos ⟨hi, .inl (mem_univ _)⟩]
theorem freeAt_leave {v : View p} {chals : List Chal} {i : ℕ} (hi : i < chals.length)
    (a : ∀ x ∈ v.list.positions, W.desk.book.mark j (.attempt x.attempt) = some (.listed v.list.coin))
    (b : ∀ x ∈ v.list.positions.drop chals.length, W.desk.book.mark j (.kit x.kit) = some (.listed v.list.coin)) :
    let B := W.desk.book.leave j v.list.coin fun y =>
      W.desk.book.mark j y = some (.listed v.list.coin) ∧ ∃ x ∈ v.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
    FreeAt v.list i chals.length { W with desk := { W.desk with book := B } } j := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp only [Book.leave, Book.setMarks, update_self]
  · have := a x (List.mem_of_mem_drop hx)
    rw [if_pos (show W.desk.book.In j _ _ from .inl this), if_pos ⟨this, x, hx, .inl rfl⟩]
  · have := b x hx
    rw [show chals.length = i + 1 + (chals.length - (i + 1)) by omega, ← List.drop_drop] at hx
    rw [if_pos (show W.desk.book.In j _ _ from .inl this), if_pos ⟨this, x, List.mem_of_mem_drop hx, .inr rfl⟩]
theorem show_move {v : View p} {chals : List Chal} {i : Fin 16} {k : p.Party → X.R.K} (key' : W.desk.book.key ≠ none)
    (o : W.desk.book.lists j v.list.coin = some ⟨v, chals, done v⟩)
    (a : ∀ x ∈ v.list.positions, W.desk.book.mark j (.attempt x.attempt) = some (.listed v.list.coin))
    (b : ∀ x ∈ v.list.positions.drop chals.length, W.desk.book.mark j (.kit x.kit) = some (.listed v.list.coin))
    (hi : i.val < done v) (hd : done v ≤ chals.length) (hk : k j = seedOf C' g W.desk v i j true)
    (h : Plays C C' Q key g ((Notice.show v.list.coin i k).honest j) (F, W, V) () t) :
    ∃ W', t = (F, W', V) ∧ Touch v.list j W W' ∧ FreeAt v.list i chals.length W' j := by
  obtain ⟨F', W', V'⟩ := t
  obtain ⟨r, h₀, -⟩ := path_map.1 h
  clear h
  obtain ⟨rfl, h⟩ := (plays_late (x := .show j v.list.coin i (k j)) (by simp) (by simp)).1 h₀
  simp only [step, mem_fixed_map, fixed_rear_lift] at h
  obtain ⟨y, h, e⟩ := h
  cases e
  rw [wire_show key' o hi hk h]
  exact ⟨_, rfl, (leave_touch _ subset_rfl).1, freeAt_leave (by omega) a b⟩
end RobustTables.Sound.Requests
