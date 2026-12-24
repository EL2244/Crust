import RobustTables.Proof.Sound.PreparePlan

/-! # Progress: the preparers become ready, and take the commitment -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed}
namespace Ready

/-- The holders differ in the marks and the taken commitments alone, as far as the frame reads them. -/
structure Marks (W W' : X.Held) : Prop where
  answered : W'.answered = W.answered
  committed : W'.desk.committed = W.desk.committed
  book : ∃ m t, W'.desk.book = { W.desk.book with mark := m, took := t }
theorem Marks.refl (W : X.Held) : Marks W W := ⟨rfl, rfl, _, _, rfl⟩
theorem Marks.trans {W W' W'' : X.Held} (h : Marks W W') (h' : Marks W' W'') : Marks W W'' := by
  obtain ⟨m, t, e⟩ := h.book; obtain ⟨m', t', e'⟩ := h'.book
  exact ⟨h'.answered.trans h.answered, h'.committed.trans h.committed, m', t', by rw [e', e]⟩
theorem Marks.keyed {W W' : X.Held} (h : Marks W W') : W'.desk.book.key = W.desk.book.key := by obtain ⟨m, t, e⟩ := h.book; rw [e]
theorem Marks.made {W W' : X.Held} (h : Marks W W') : W'.desk.book.made = W.desk.book.made := by obtain ⟨m, t, e⟩ := h.book; rw [e]
theorem Marks.counted {W W' : X.Held} (h : Marks W W') : W'.desk.book.committed = W.desk.book.committed := by obtain ⟨m, t, e⟩ := h.book; rw [e]
theorem Marks.tries {W W' : X.Held} (h : Marks W W') : W'.desk.book.tries = W.desk.book.tries := by obtain ⟨m, t, e⟩ := h.book; rw [e]
/-- The frame of a batch, from the marks. -/
theorem Marks.near {b : Name} {s t : X.State} (h : Marks s.2.1 t.2.1) (h₁ : ∀ j b', b' ≠ b → t.1.stage j b' = s.1.stage j b') (h₂ : t.1.spoiled = s.1.spoiled)
    (h₃ : t.1.chosen = s.1.chosen) (h₄ : t.1.summed = s.1.summed)
    (m : ∀ j y, X.batch y ≠ b → t.2.1.desk.book.mark j y = s.2.1.desk.book.mark j y)
    (k : ∀ j a, X.batch (.attempt a) ≠ b → t.2.1.desk.book.took j a = s.2.1.desk.book.took j a) : Near b s t :=
  ⟨fun b' n f => ⟨fun j => (h₁ j b' n).trans (f.stage j), h₂ ▸ f.spoiled, h₃ ▸ f.chosen, h.made ▸ f.made, h₄ ▸ f.summed, h.committed ▸ f.committed⟩,
    m, k, h.answered, fun n i => by unfold Budget at *; rwa [h.tries, h.counted]⟩

theorem plays_ready {j : p.Party} {b : Name} {s t : X.State} {r} (h : Plays C C' Q key g (play (.ready j b)) s r t) : t = (s.1.note ∅ (.ready j b), s.2) :=
  (Prod.mk.inj (mem_fixed_pure.1 (plays_play.1 h))).2
/-- A party takes a kit or a coin. -/
theorem plays_hold {j : p.Party} {y : Item} {F : X.Front} {W : X.Held} {V : Vault p} {t : X.State} {r k} (may : F.MayHold j y) (hk : W.desk.book.key = some k)
    (hj : j ∈ p.preparers \ C) (hy : y ∈ W.desk.book.made) (hm : W.desk.book.mark j y = none) (na : ∀ a, y ≠ .attempt a)
    (h : Plays C C' Q key g (play (.hold j y)) (F, W, V) r t) :
    t.1 = F ∧ Marks W t.2.1 ∧ t.2.1.desk.book.took = W.desk.book.took ∧
      t.2.1.desk.book.mark = update W.desk.book.mark j (update (W.desk.book.mark j) y (some .free)) := by
  rw [plays_play] at h
  simp only [Firm.move, if_pos may, mem_fixed_map, fixed_whole_lift] at h
  obtain ⟨x, hx, e⟩ := h
  obtain ⟨a, B, V', h1, h2⟩ := (mem_step_call (x := .hold j y) ⟨trivial, trivial⟩).1 hx
  simp only [Book.step, hk, Book.act, if_pos (⟨hj, hy, hm⟩ : _ ∧ _ ∧ _), path_pure, Prod.mk.injEq] at h1
  obtain ⟨⟨-, rfl⟩, rfl⟩ := h1
  have h3 : x = _ := h2
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  subst h3
  refine ⟨rfl, ⟨rfl, rfl, _, _, rfl⟩, rfl, ?_⟩
  cases y with
  | attempt n => exact (na n rfl).elim
  | _ => rfl
/-- A party takes the commitment of an attempt. -/
theorem plays_take {j : p.Party} {a : Name} {w} {F : X.Front} {W : X.Held} {V : Vault p} {t : X.State} {r k} (hk : W.desk.book.key = some k)
    (hm : W.desk.book.mark j (.attempt a) = some .waits) (hc : (j, a) ∈ W.desk.committed) (hb : a ∈ W.desk.book.committed)
    (h : Plays C C' Q key g (signers (.take j a w)) (F, W, V) r t) :
    t.1 = F ∧ Marks W t.2.1 ∧ t.2.1.desk.book.took = update W.desk.book.took j (update (W.desk.book.took j) a w) ∧
      t.2.1.desk.book.mark = update W.desk.book.mark j (update (W.desk.book.mark j) (.attempt a) (some .free)) := by
  obtain ⟨e, hx⟩ := (plays_late (x := .call (.take j a w) fun _ => {}) (by simp) (by simp)).1 h
  obtain ⟨x, B, V', h1, h2⟩ := (mem_step_call (x := .take j a w) ⟨hc, trivial⟩).1 hx
  simp only [Book.step, hk, Book.act, if_pos (⟨hm, hb⟩ : _ ∧ _), path_pure, Prod.mk.injEq] at h1
  obtain ⟨⟨-, rfl⟩, rfl⟩ := h1
  have h3 : (r, t.2) = _ := h2
  have h4 := (Prod.mk.inj h3).2
  refine ⟨e, ?_⟩
  rw [h4]
  exact ⟨⟨rfl, rfl, _, _, rfl⟩, rfl, rfl⟩

/-- A ready party takes all kits and coins of a list of items. -/
theorem holds_all {ε : ℝ} (ok : X.Ok ε) {j : p.Party} {b : Name} {F : X.Front} {k} (hj : j ∉ C) (st : F.stage j b = .ready) (l : List Item) (nd : l.Nodup)
    (hl : ∀ y ∈ l, X.batch y = b) {W : X.Held} {V : Vault p} {t : X.State} (hk : W.desk.book.key = some k) (hy : ∀ y ∈ l, y ∈ W.desk.book.made)
    (hm : ∀ y ∈ l, W.desk.book.mark j y = none)
    (h : Plays C C' Q key g (l.forM fun | .attempt _ => pure () | y => play (.hold j y)) (F, W, V) () t) :
    t.1 = F ∧ Marks W t.2.1 ∧ t.2.1.desk.book.took = W.desk.book.took ∧ ∀ i y, t.2.1.desk.book.mark i y =
      if i = j ∧ y ∈ l ∧ ∀ a, y ≠ .attempt a then some .free else W.desk.book.mark i y := by
  induction l generalizing W V with
  | nil => obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .refl _, rfl, fun i y => by simp⟩
  | cons y l ih =>
    obtain ⟨_, ⟨F', W', V'⟩, h1, h2⟩ := path_bind.1 h
    have nd' := List.nodup_cons.1 nd
    have hl' : ∀ y ∈ l, X.batch y = b := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases na : ∀ a, y ≠ .attempt a
    · have h1' : Plays C C' Q key g (play (.hold j y)) (F, W, V) () (F', W', V') := by
        cases y with
        | attempt a => exact (na a rfl).elim
        | _ => exact h1
      have may : F.MayHold j y := by
        have := hl y List.mem_cons_self
        cases y with
        | attempt a => exact (na a rfl).elim
        | _ => exact .inl (this ▸ st)
      obtain ⟨e1, e2, e3, e4⟩ := plays_hold may hk (by simp [ok.holders.2.2, hj]) (hy y List.mem_cons_self) (hm y List.mem_cons_self) na h1'
      dsimp only at e1 e2 e3 e4
      subst e1
      obtain ⟨f1, f2, f3, f4⟩ := ih nd'.2 hl' (e2.keyed.trans hk) (fun x hx => e2.made ▸ hy x (List.mem_cons_of_mem _ hx)) (fun x hx => by
        rw [e4, update_self, update_of_ne (fun e : x = y => nd'.1 (e ▸ hx))]; exact hm x (List.mem_cons_of_mem _ hx)) h2
      refine ⟨f1, e2.trans f2, f3.trans e3, fun i x => ?_⟩
      rw [f4, e4]
      by_cases hi : i = j
      · subst hi
        rw [update_self]
        by_cases hx : x = y
        · subst hx; simp [na]
        · rw [update_of_ne hx]; simp [hx]
      · simp [hi]
    · obtain ⟨a, rfl⟩ : ∃ a, y = .attempt a := by simpa using na
      obtain ⟨-, e⟩ := h1
      cases e
      obtain ⟨f1, f2, f3, f4⟩ := ih nd'.2 hl' hk (fun x hx => hy x (List.mem_cons_of_mem _ hx)) (fun x hx => hm x (List.mem_cons_of_mem _ hx)) h2
      refine ⟨f1, f2, f3, fun i x => ?_⟩
      rw [f4]
      refine if_congr (and_congr_right fun _ => ?_) rfl rfl
      exact ⟨fun c => ⟨List.mem_cons_of_mem _ c.1, c.2⟩, fun c => ⟨(List.mem_cons.1 c.1).resolve_left (c.2 a), c.2⟩⟩
/-- The state after the parties of `D` have become ready. -/
structure After (b : Name) (s : X.State) (D : Finset p.Party) (t : X.State) : Prop where
  front : ∃ live, t.1 = { s.1 with stage := fun j b' => if j ∈ D ∧ b' = b then .ready else s.1.stage j b', live := live }
  marks : Marks s.2.1 t.2.1
  took : t.2.1.desk.book.took = s.2.1.desk.book.took
  mark : ∀ i y, t.2.1.desk.book.mark i y = if i ∈ D ∧ y ∈ X.items b ∧ ∀ a, y ≠ .attempt a then some .free else s.2.1.desk.book.mark i y
/-- The state after the parties of `D` have taken the commitment. -/
structure Taken (a : Name) (w : Moulin.Digits) (s : X.State) (D : Finset p.Party) (t : X.State) : Prop where
  front : t.1 = s.1
  marks : Marks s.2.1 t.2.1
  took : ∀ i x, t.2.1.desk.book.took i x = if i ∈ D ∧ x = a then w else s.2.1.desk.book.took i x
  mark : ∀ i y, t.2.1.desk.book.mark i y = if i ∈ D ∧ y = .attempt a then some .free else s.2.1.desk.book.mark i y
end Ready
open Ready

theorem readies_of (_ : Keeps) (_ : KeepsNet) : Readies := by
  intro p X C C' Q ε key g Z fine b u u' set un st h
  obtain ⟨s, h1, q⟩ := runs_notice h
  have A : After b u.2 (X.crew b \ C) s := by
    refine plays_notice (I := After b u.2) (fun D j s t _ hj hD i hp => ?_) h1 ⟨⟨u.2.1.live, by simp⟩, .refl _, rfl, by simp⟩
    obtain ⟨F, W, V⟩ := s
    obtain ⟨_, s', p1, p2⟩ := path_bind.1 hp
    obtain ⟨live, e⟩ := i.front
    dsimp only at e
    have c : F.stage j b = .locked ∧ b ∉ F.spoiled := by rw [e]; exact ⟨by simpa [hD] using st j hj, un.spoiled⟩
    rw [plays_ready p1, Front.note, if_pos c] at p2
    obtain ⟨f1, f2, f3, f4⟩ := holds_all fine.ok (b := b) (mem_sdiff.1 hj).2 (by simp [Front.move]) _ (fine.ok.items b).1 (fun y hy => ((fine.ok.items b).2 y).1 hy)
      (i.marks.keyed.trans set.key) (fun y hy => i.marks.made ▸ set.sane.named y (un.named y hy)) (fun y hy => by
        rw [i.mark, if_neg (fun c => hD c.1)]; exact un.marks j y hy) p2
    refine ⟨⟨insert b live, ?_⟩, i.marks.trans f2, f3.trans i.took, fun x y => ?_⟩
    · rw [f1, e]
      simp only [Front.move, Front.mk.injEq, and_true, true_and]
      funext x b'
      by_cases hx : x = j
      · subst hx; by_cases hb : b' = b <;> simp [hb, hD]
      · simp [hx]
    · rw [f4, i.mark]
      by_cases hx : x = j <;> simp [hx, hD]
  obtain ⟨live, e⟩ := A.front
  have e' : u'.2.1 = _ := q.front.trans e
  have w : u'.2.2.1 = s.2.1 := q.held
  have near : Near b u.2 s := A.marks.near (fun j b' n => by rw [e]; simp [n]) (by rw [e]) (by rw [e]) (by rw [e])
    (fun j y n => by rw [A.mark, if_neg fun c => n (((fine.ok.items b).2 y).1 c.2.1)]) fun j a _ => by rw [A.took]
  refine ⟨Inside.trans (u' := (u.1, s)) ⟨near, fun _ _ => rfl⟩ (quiet_inside q b), ⟨by rw [e'], q.roots⟩, fun j hj => by rw [e']; simp only [hj, and_self, if_true],
    by rw [e']; exact un.named, fun y hy na j hj => by rw [w, A.mark, if_pos ⟨hj, hy, na⟩], fun j a ha => ?_, by rw [w, A.marks.committed]; exact un.committed,
    by rw [e']; exact un.summed, by rw [e']; exact un.chosen⟩
  rw [w, A.mark, if_neg fun c => c.2.2 a rfl]
  exact un.marks j _ (mem_attempts.1 ha)

theorem takes_of (_ : Keeps) (_ : KeepsNet) : Takes := by
  intro p X C C' Q ε key g Z fine b a w u u' set ha wait h
  obtain ⟨s, h1, q⟩ := runs_notice h
  have A : Taken a w u.2 (X.crew b \ C) s := by
    refine plays_notice (I := Taken a w u.2) (fun D j s t _ hj hD i hp => ?_) h1 ⟨rfl, .refl _, by simp, by simp⟩
    obtain ⟨F, W, V⟩ := s
    obtain ⟨r, p1, -⟩ := path_map.1 hp
    obtain ⟨f1, f2, f3, f4⟩ := plays_take (i.marks.keyed.trans set.key) (by rw [i.mark, if_neg fun c => hD c.1]; exact (wait j hj).1)
      (i.marks.committed ▸ (wait j hj).2.1) (i.marks.counted ▸ (wait j hj).2.2) p1
    refine ⟨f1.trans i.front, i.marks.trans f2, fun x y => ?_, fun x y => ?_⟩
    · have := i.took x y
      rw [f3]
      by_cases hx : x = j
      · subst hx; rw [update_self]; by_cases hy : y = a
        · simp [hy]
        · rw [update_of_ne hy]; simpa [hy] using this
      · rw [update_of_ne hx]; simpa [hx] using this
    · have := i.mark x y
      rw [f4]
      by_cases hx : x = j
      · subst hx; rw [update_self]; by_cases hy : y = .attempt a
        · simp [hy]
        · rw [update_of_ne hy]; simpa [hy] using this
      · rw [update_of_ne hx]; simpa [hx] using this
  have e : u'.2.1 = u.2.1 := q.front.trans A.front
  have hw : u'.2.2.1 = s.2.1 := q.held
  have hb := (batch_attempt fine.ok).1 ha
  have near : Near b u.2 s := A.marks.near (fun _ _ _ => by rw [A.front]) (by rw [A.front]) (by rw [A.front]) (by rw [A.front])
    (fun j y n => by rw [A.mark]; exact if_neg fun c => n (by rw [c.2]; exact hb)) fun j x n => by rw [A.took]; exact if_neg fun c => n (by rw [c.2]; exact hb)
  refine ⟨Inside.trans (u' := (u.1, s)) ⟨near, fun _ _ => rfl⟩ (quiet_inside q b), ⟨by rw [e], q.roots⟩, e, fun j hj => ?_, fun j y n => ?_, fun j x n => ?_,
    by rw [hw, A.marks.committed], by rw [hw, A.marks.counted]⟩
  · rw [hw, A.mark, A.took, if_pos ⟨hj, rfl⟩, if_pos ⟨hj, rfl⟩]; exact ⟨rfl, rfl⟩
  · rw [hw, A.mark, if_neg fun c => n c.2]
  · rw [hw, A.took, if_neg fun c => n c.2]

end RobustTables.Sound.Batch
