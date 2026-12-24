import RobustTables.Proof.Sound.Stays

/-! # Progress: the answers of honest signers in (Z1) and (Z2) -/
noncomputable section
namespace RobustTables.Sound.Rescue
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats}

/-- The book after Reclaim. -/
def reclaimed (B : Book p) (j : p.Party) (n i : ℕ) : Book p := match B.lists j n with
  | some o => if i < o.sent then
      B.leave j n fun y => B.mark j y = some (.listed n) ∧ ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit else B
  | none => B
/-- A true showing is Reclaim. -/
theorem mem_show {W : Desk X.R} {V : Vault p} {j : p.Party} {n i : ℕ} {k : X.R.K} {o : Open p} (hk : W.book.key ≠ none)
    (hl : ∀ o', W.book.lists j n = some o' → o' = o)
    (e : k = (W.at' (some (.kit (position o.view i).kit))).accept C' (g.table (.kitKeys (position o.view i).kit)) j) {r}
    (h : r ∈ (fixed g.wire (Wire.move C C' Q key (.show j n i k) (W, V))).support) : r.2.1 = { W with book := reclaimed W.book j n i } := by
  obtain ⟨κ, hκ⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Wire.move, Desk.kitAt] at h
  cases hb : W.book.lists j n with
  | none =>
    simp only [hb, Option.bind_none, Option.elim_none, mem_fixed_pure] at h
    simp only [h, reclaimed, hb]
  | some o' =>
    obtain rfl := hl o' hb
    by_cases hi : i < o'.sent
    · simp only [hb, Option.bind_some, if_pos hi, Option.elim_some, mem_fixed_bind, mem_kitKeys, exists_eq_left, if_pos e, mem_fixed_map, mem_booked] at h
      obtain ⟨a, h, rfl⟩ := h
      replace h := mem_booked.1 h
      unfold Book.step at h
      rw [hκ] at h
      have e := congrArg Prod.snd h.1
      simp only [hb, mem_univ, true_or, and_true, if_pos hi] at e
      simp only [e, reclaimed, hb, if_pos hi]
    · simp only [hb, Option.bind_some, if_neg hi, Option.elim_none, mem_fixed_pure] at h
      simp only [h, reclaimed, hb, if_neg hi]
theorem mem_onShowing {β : Type} {W : X.Held} {V : Vault p} {j : p.Party} {n : Name} {i : Fin 16} {k : X.R.K} {o : Open p}
    {f : Open p → X.Held → X.Rear (β × X.Held)} (hk : W.desk.book.key ≠ none) (hs : W.seen j n = some o) (hh : (j, n) ∈ W.holds) (hi : i.val < o.sent)
    (hl : ∀ o', W.desk.book.lists j n = some o' → o' = o)
    (e : k = (W.desk.at' (some (.kit (position o.view i).kit))).accept C' (g.table (.kitKeys (position o.view i).kit)) j) {r}
    (h : r ∈ (fixed g.rear (onShowing C C' Q key j n i k W V f)).support) :
    ∃ x ∈ (fixed g.rear (f o { W with desk := { W.desk with book := reclaimed W.desk.book j n i } })).support, r = (some x.1, x.2, V) := by
  simp only [onShowing, hs, Option.elim_some, if_pos (And.intro hh hi), mem_fixed_bind, fixed_rear_lift, mem_kitKeys, exists_eq_left, if_pos e,
    mem_fixed_map] at h
  obtain ⟨a, h1, x, h2, rfl⟩ := h
  rw [mem_show hk hl e h1] at h2
  exact ⟨x, h2, rfl⟩

/-- What showings leave alone. -/
structure Near (W W' : X.Held) : Prop where
  seen : W'.seen = W.seen
  holds : W'.holds = W.holds
  answered : W'.answered = W.answered
  named : W'.desk.named = W.desk.named
  committed : W'.desk.committed = W.desk.committed
  key : W'.desk.book.key = W.desk.book.key
  made : W'.desk.book.made = W.desk.book.made
  tries : W'.desk.book.tries = W.desk.book.tries
  took : W'.desk.book.took = W.desk.book.took
  free : ∀ j y, W.desk.book.mark j y = some .free → W'.desk.book.mark j y = some .free
  told : ∀ j, W.told j ⊆ W'.told j
theorem Near.refl (W : X.Held) : Near W W := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩
theorem Near.trans {W W' W'' : X.Held} (h : Near W W') (h' : Near W' W'') : Near W W'' :=
  ⟨h'.seen.trans h.seen, h'.holds.trans h.holds, h'.answered.trans h.answered, h'.named.trans h.named, h'.committed.trans h.committed,
    h'.key.trans h.key, h'.made.trans h.made, h'.tries.trans h.tries, h'.took.trans h.took, fun j y e => h'.free j y (h.free j y e),
    fun j => (h.told j).trans (h'.told j)⟩
theorem Near.beside {N : X.Net Z.σ} {F : X.Front} {W W' : X.Held} {V : Vault p} (h : Near W W') (l : Listing p) : Beside Z l (N, F, W, V) (N, F, W', V) :=
  ⟨rfl, ⟨V.shifts, rfl, fun _ _ h => h⟩, rfl, rfl, h.named, h.key, h.made, h.committed, h.tries, h.took, fun j y _ => h.free j y,
    fun j n _ => by rw [h.answered]⟩
theorem Near.at' {W W' : X.Held} (h : Near W W') (y) : W'.desk.at' y = W.desk.at' y := by simp only [Desk.at', h.named]
theorem Near.placesAt {W W' : X.Held} (h : Near W W') (V v i c j) : placesAt C' key W'.desk V v i c j = placesAt C' key W.desk V v i c j := by
  simp only [Firm.placesAt, h.at']
theorem reclaimed_other (B : Book p) {j l : p.Party} (h : l ≠ j) (n i : ℕ) :
    (reclaimed B j n i).lists l = B.lists l ∧ (reclaimed B j n i).mark l = B.mark l := by
  unfold reclaimed
  split
  · split
    · simp only [Book.leave, Book.setMarks, update_of_ne h, and_self]
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem near_reclaimed (W : X.Held) (j : p.Party) (n i : ℕ) (t) (ht : ∀ l, W.told l ⊆ t l) :
    Near W { W with desk := { W.desk with book := reclaimed W.desk.book j n i }, told := t } := by
  have e : ∀ keep, Near W { W with desk := { W.desk with book := W.desk.book.leave j n keep }, told := t } := fun keep => by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun l y h => ?_, ht⟩
    by_cases e : l = j
    · subst e
      simp only [Book.leave, Book.setMarks, update_self, Book.In, h]
      simp
    · simpa only [Book.leave, Book.setMarks, update_of_ne e] using h
  have e' : Near W { W with told := t } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, ht⟩
  unfold reclaimed
  split
  · split
    exacts [e _, e']
  · exact e'
/-- The part of `Opened` and of `Freed` at one party. -/
def OpenAt (v : View p) (chals : List Chal) (B : Book p) (j : p.Party) : Prop := B.lists j v.list.coin = some ⟨v, chals, done v⟩ ∧
  (∀ x ∈ v.list.positions, B.mark j (.attempt x.attempt) = some (.listed v.list.coin)) ∧
  ∀ x ∈ v.list.positions.drop chals.length, B.mark j (.kit x.kit) = some (.listed v.list.coin)
def FreeAt (l : Listing p) (i n : ℕ) (B : Book p) (j : p.Party) : Prop :=
  (∀ x ∈ l.positions.drop (i + 1), B.mark j (.attempt x.attempt) = some .free) ∧ ∀ x ∈ l.positions.drop n, B.mark j (.kit x.kit) = some .free
theorem free_reclaimed {v : View p} {chals : List Chal} {B : Book p} {j : p.Party} {i : ℕ} (h : OpenAt v chals B j) (hi : i < done v)
    (hd : done v ≤ chals.length) : FreeAt v.list i chals.length (reclaimed B j v.list.coin i) j := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [reclaimed, h1, if_pos hi, FreeAt, Book.leave, Book.setMarks, update_self]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := h2 x (List.mem_of_mem_drop hx)
    exact (if_pos (Or.inl this)).trans (congrArg some (if_pos ⟨this, x, hx, .inl rfl⟩))
  · have := h3 x hx
    have m : x ∈ v.list.positions.drop (i + 1) := by
      have e : chals.length = i + 1 + (chals.length - (i + 1)) := by omega
      rw [e, ← List.drop_drop] at hx
      exact List.mem_of_mem_drop hx
    exact (if_pos (Or.inl this)).trans (congrArg some (if_pos ⟨this, x, m, .inr rfl⟩))

/-- The honest parties of `S` hold the list, and are shown their accept seeds. -/
structure Showing (C C' : Finset p.Party) (g : X.Fixed) (v : View p) (chals : List Chal) (i : Fin 16) (k : p.Party → X.R.K) (S : Finset p.Party)
    (W : X.Held) : Prop where
  key : W.desk.book.key ≠ none
  low : i.val < done v
  held : ∀ j ∈ S \ C, W.seen j v.list.coin = some ⟨v, chals, done v⟩ ∧ (j, v.list.coin) ∈ W.holds ∧
    (∀ o, W.desk.book.lists j v.list.coin = some o → o = ⟨v, chals, done v⟩) ∧ k j = seedOf C' g W.desk v i j true
/-- A round of showings. Each honest party answers by `y`, and adds the statement `c`, if there is one. -/
theorem plays_showing {β : Type} {v : View p} {chals : List Chal} {i : Fin 16} {k : p.Party → X.R.K} {S : Finset p.Party} {F : X.Front} {W : X.Held}
    {V : Vault p} (hS : Showing C C' g v chals i k S W) (hd : done v ≤ chals.length) {mv : p.Party → X.Player (Option β)} {y : p.Party → β}
    {c : p.Party → Set X.Aft} {f : p.Party → Open p → X.Held → X.Rear (β × X.Held)}
    (hm : ∀ j W' a t, Plays C C' Q key g (mv j) (F, W', V) a t → t.1 = F ∧ (a, t.2) ∈ (fixed g.rear (onShowing C C' Q key j v.list.coin i (k j) W' V (f j))).support)
    (hf : ∀ j W', W'.desk.named = W.desk.named → ∀ x ∈ (fixed g.rear (f j ⟨v, chals, done v⟩ W')).support,
      x.1 = y j ∧ ∃ t, x.2 = { W' with told := t } ∧ (∀ l, W'.told l ⊆ t l) ∧ c j ⊆ t j) {b t}
    (h : Plays C C' Q key g (each p.N fun j => if j ∈ S \ C then mv j else pure none) (F, W, V) b t) :
    ∃ W', t = (F, W', V) ∧ Near W W' ∧ ∀ j ∈ S \ C, b j = some (y j) ∧ c j ⊆ W'.told j ∧
      (OpenAt v chals W.desk.book j → FreeAt v.list i chals.length W'.desk.book j) := by
  have := plays_round (P := fun j a => a = some (y j)) (I := fun D s => ∃ W', s = (F, W', V) ∧ Near W W' ∧
      (∀ j ∉ D, W'.desk.book.lists j = W.desk.book.lists j ∧ W'.desk.book.mark j = W.desk.book.mark j) ∧
      ∀ j ∈ D, c j ⊆ W'.told j ∧ (OpenAt v chals W.desk.book j → FreeAt v.list i chals.length W'.desk.book j)) ?_ h
    ⟨W, rfl, .refl W, fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd h (notMem_empty _)⟩
  · obtain ⟨⟨W', e, n, -, h2⟩, h3⟩ := this
    exact ⟨W', e, n, fun j hj => ⟨h3 j hj, h2 j hj⟩⟩
  rintro D j s a ⟨F', W₂, V₂⟩ - hj hD ⟨W', rfl, n, h1, h2⟩ hp
  obtain ⟨eF, hq⟩ := hm j W' a _ hp
  obtain rfl : F' = F := eF
  obtain ⟨s1, s2, s3, s4⟩ := hS.held j hj
  obtain ⟨x, hx, e⟩ := mem_onShowing (o := ⟨v, chals, done v⟩) (k := k j) (C' := C') (g := g) (n.key ▸ hS.key) (n.seen ▸ s1) (n.holds ▸ s2) hS.low
    (by rw [(h1 j hD).1]; exact s3) (by rw [s4, n.at']; rfl) hq
  obtain ⟨e1, t, e2, h3, h4⟩ := hf j { W' with desk := { W'.desk with book := reclaimed W'.desk.book j v.list.coin i } } n.named x hx
  obtain ⟨rfl, rfl, rfl⟩ : a = some x.1 ∧ W₂ = x.2 ∧ V₂ = V := by simpa only [Prod.mk.injEq] using e
  have n' := near_reclaimed W' j v.list.coin i t h3
  refine ⟨⟨x.2, rfl, e2 ▸ n.trans n', fun l hl => ?_, fun l hl => ?_⟩, by rw [e1]⟩
  · rw [mem_insert, not_or] at hl
    have := reclaimed_other W'.desk.book hl.1 v.list.coin i
    rw [e2]
    exact ⟨this.1.trans (h1 l hl.2).1, this.2.trans (h1 l hl.2).2⟩
  · rw [e2]
    rcases mem_insert.1 hl with rfl | hl
    · refine ⟨h4, fun o => free_reclaimed ?_ hS.low hd⟩
      simpa only [OpenAt, (h1 l hD).1, (h1 l hD).2] using o
    · exact ⟨(h2 l hl).1.trans (h3 l), fun o => ⟨fun x hx => n'.free _ _ (((h2 l hl).2 o).1 x hx), fun x hx => n'.free _ _ (((h2 l hl).2 o).2 x hx)⟩⟩

end RobustTables.Sound.Rescue
