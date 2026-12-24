import MoulinCores.Proof.Reader.Decay

/-! # The acts inside a batch: new items, entries, roundings and spoils -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p} {N : Counts}

theorem Book.Sound.made (hs : B.Sound C) (y) (hy : ∀ m, y = .nonce m → ∃ r, B.At m.1 r ∧ r.program = .nonces ∧ m.2 < r.size) :
    Book.Sound C { B with made := insert y B.made } :=
  { hs with
    born := fun m e => e.elim (fun e => hy m e.symm) (hs.born m)
    joined := fun l n e => let ⟨r, a, b, c⟩ := hs.joined l n e
      ⟨r, a, b, fun y hy => ⟨(c y hy).1, .inr (c y hy).2.1, (c y hy).2.2⟩⟩
    held := fun l y e => ⟨(hs.held l y e).1, .inr (hs.held l y e).2⟩ }

theorem Request.new_nonce {r : Request p} {n m} (h : r.New n (.nonce m)) : r.program = .nonces ∧ m.2 < r.size := by
  obtain ⟨i, hi, e⟩ := h
  cases x : r.program <;> simp only [x] at e
  · obtain ⟨b, -, e⟩ := e; cases e
  · cases e; exact ⟨rfl, hi⟩
  · cases e

theorem Inv.nonce (h : Inv C B s) {n known r} (hr : B.At n.1 r) (new : r.New n.1 (.nonce n)) (hn : .nonce n ∉ B.made) : s.Allows N (.nonce n known) ∧
    ∀ e, Inv C { B with made := insert (.nonce n) B.made } (s.note (.nonce n known) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  refine ⟨by_contra fun e => hn ((hl.covers n).1 e), fun e => ⟨hs.made _ (fun m e => by cases e; exact ⟨r, hr, Request.new_nonce new⟩), { hl with
    covers := fun m => ?_, pools := fun m => ?_, births := fun m => ?_ }, { hm with }⟩⟩
  · by_cases x : m = n <;> simp [Seen.note, x, ← hl.covers]
  · simpa [Seen.note] using hl.pools m
  · simpa [Seen.note] using hl.births m
theorem Inv.kit (h : Inv C B s) {n known} (hn : .kit n ∉ B.made) : s.Allows N (.kit n known) ∧
    ∀ e, Inv C { B with made := insert (.kit n) B.made } (s.note (.kit n known) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  refine ⟨by_contra fun e => hn ((hl.pools n).1 e), fun e => ⟨hs.made _ (fun m e => by cases e), { hl with
    covers := fun m => ?_, pools := fun m => ?_, births := fun m => ?_ }, { hm with }⟩⟩
  · simpa [Seen.note] using hl.covers m
  · by_cases x : m = n <;> simp [Seen.note, x, ← hl.pools]
  · simpa [Seen.note] using hl.births m
theorem Inv.block (h : Inv C B s) {n v} (hn : .block n ∉ B.made) : s.Allows N (.block n v) ∧
    ∀ e, Inv C { B with made := insert (.block n) B.made } (s.note (.block n v) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  refine ⟨by_contra fun e => hn ((hl.births n).1 e), fun e => ⟨hs.made _ (fun m e => by cases e), { hl with
    covers := fun m => ?_, pools := fun m => ?_, births := fun m => ?_ }, { hm with }⟩⟩
  · simpa [Seen.note] using hl.covers m
  · simpa [Seen.note] using hl.pools m
  · by_cases x : m = n <;> simp [Seen.note, x, ← hl.births]

theorem Inv.start (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) {a r} (ha : B.Tries a r) (hon' : ∀ l ∈ r.honest C, B.status l a.1 ≠ .idle)
    (hn : a ∉ B.started) (ht : B.tries < N.tries) (hb : ∀ b, .block (r.blockAt a.1 a.2 b) ∈ B.made) :
    let π : Plan p := ⟨r.honest C, r.nonce a.2, (B.splits (r.nonce a.2).1).elim ⟨0, 0⟩ (· (r.nonce a.2).2), fun b => (r.blockAt a.1 a.2 b).1⟩
    s.Allows N (.start a π) ∧ ∀ e, Inv C { B with started := insert a B.started, tries := B.tries + 1 } (s.note (.start a π) e) := by
  intro π
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨l, hon⟩ := exists_honest ok hC r
  obtain ⟨x, y, z⟩ := hs.carried ha.1 (hon' l hon) (Request.carries_nonce ha.2.1 ha.2.2)
  refine ⟨⟨by_contra fun e => hn ((hl.plans a).1 e), hl.tries ▸ ht, (hl.covers _).2 y, fun b => (hl.births _).2 (hb b),
    (sure_le_honest ok hC r).1, (sure_le_honest ok hC r).2, ?_⟩, fun e => ⟨{ hs with }, { hl with
      plans := fun m => ?_, plan := fun m e => ?_, rounded := hl.rounded.trans (Set.subset_insert ..)
      tries := congrArg (· + 1) hl.tries }, { hm with }⟩⟩
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (hs.passed l _ x).1
    obtain ⟨r', u, v⟩ := hs.splits _ w e
    have : r'.honest C = r.honest C := by obtain ⟨r₀, z₀, z₁, -⟩ := z; unfold Request.honest; rw [u.unique z₀, z₁]
    obtain ⟨r'', u', g, lt⟩ := hs.born _ y
    obtain rfl := u.unique u'
    simpa [π, show B.splits (r.nonce a.2).1 = some w from e, this] using v g _ lt
  · by_cases x : m = a <;> simp [Seen.note, x, ← hl.plans]
  · by_cases x : m = a
    · subst x; exact ⟨r, ha, by simp [Seen.note, Seen.plan, π, Request.blockAt]⟩
    · have : (s.note (.start a π) ()).plan m = s.plan m := by simp [Seen.note, Seen.plan, x]
      rw [this]; exact hl.plan m (e.resolve_left x)

theorem Inv.enter (h : Inv C B s) {a j R u} (hj : B.status j a.1 ≠ .idle) (ha : a ∈ B.started) (hn : j ∉ B.entered a) :
    s.Allows N (.enter a j R u) ∧
    ∀ e, Inv C { B with entered := update B.entered a (insert j (B.entered a)) } (s.note (.enter a j R u) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨r, x, y, -⟩ := hl.plan a ha
  exact ⟨⟨y ▸ hs.honest x.1 hj, hl.entered ▸ hn⟩, fun e => ⟨{ hs with }, { hl with
    entered := by simp [Seen.note, hl.entered] }, { hm with }⟩⟩

theorem Inv.round (h : Inv C B s) {a r J υ v} (hr : B.At a.1 r) (ha : a ∈ B.started) (he : B.entered a = r.honest C) (hn : a ∉ B.rounded)
    (hJ : p.OnGrid J) : s.Allows N (.round a J υ v) ∧
    ∀ e, Inv C { B with rounded := insert a B.rounded } (s.note (.round a J υ v) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨r', x, y, -⟩ := hl.plan a ha
  obtain rfl := hr.unique x.1
  refine ⟨⟨(hl.plans a).2 ha, by rw [hl.entered, he, y], by_contra fun e => hn ((hl.turn a).1 e), hJ⟩, fun e => ⟨{ hs with
    passed := fun l n e => ⟨(hs.passed l n e).1, fun i r x => .inr ((hs.passed l n e).2 i r x)⟩ }, { hl with
    turn := fun m => ?_, rounded := Set.insert_subset ha hl.rounded }, { hm with }⟩⟩
  by_cases x : m = a <;> simp [Seen.note, x, ← hl.turn]

theorem Inv.spoil (h : Inv C B s) {n r} (hr : B.At n r) (hon' : ∀ l ∈ r.honest C, B.status l n ≠ .idle) (ht : r.program = .attempts)
    (hp : ¬ ∃ l, B.status l n = .passed) : Inv C { B with spoiled := insert n B.spoiled } s := by
  obtain ⟨hs, hl, hm⟩ := h
  refine ⟨{ hs with
    spoiled := fun m e => ?_, bared := fun a e => .inr (hs.bared a e)
    shown := fun β e => let ⟨a, r, x, y⟩ := hs.shown β e; ⟨a, r, .inr x, y⟩ }, { hl with }, { hm with }⟩
  rcases e with rfl | e
  · exact ⟨r, hr, ht, hon', fun l e => hp ⟨l, e⟩⟩
  · exact hs.spoiled m e

/-- In a spoiled batch each honest signer has joined and has not passed. -/
theorem Book.Sound.stuck (hs : B.Sound C) {n r l} (hn : n ∈ B.spoiled) (hr : B.At n r) (hl : l ∈ r.honest C) :
    B.status l n = .joined ∨ B.status l n = .failed := by
  obtain ⟨r', a, -, c, d⟩ := hs.spoiled n hn
  obtain rfl := hr.unique a
  have := c l hl; have := d l
  cases e : B.status l n <;> simp_all

theorem Inv.showBlock (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) {n i r b} (hr : B.At n r) (hn : n ∈ B.spoiled) (hi : i < r.size)
    (hb : .block (r.blockAt n i b) ∈ B.made) (hw : r.blockAt n i b ∉ B.shown) : s.Allows N (.spoilBlock (r.blockAt n i b)) ∧
    ∀ e, Inv C { B with shown := insert (r.blockAt n i b) B.shown } (s.note (.spoilBlock (r.blockAt n i b)) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  have ht : B.Tries (n, i) r := by
    obtain ⟨r', a, b, -⟩ := hs.spoiled n hn
    obtain rfl := hr.unique a
    exact ⟨hr, b, hi⟩
  have un : s.reader (r.blockAt n i b) = none := by
    match e : s.reader (r.blockAt n i b) with
    | none => rfl
    | some none => exact (hw (hl.bySpoil _ e)).elim
    | some (some (a, c)) =>
      exfalso
      obtain ⟨r', x, y, z⟩ := hl.byAttempt _ a c e
      obtain ⟨l, ho⟩ := exists_honest_opener ok hC r'.crew b
      obtain ⟨v, o⟩ := Option.ne_none_iff_exists'.1 (z l ho)
      obtain ⟨-, -, -, -, r'', f, -⟩ := hs.opens a _ l v o
      obtain rfl := x.unique f.1
      obtain ⟨l', ho'⟩ := exists_honest ok hC r
      have cr : r'.crew = r.crew := hs.block_crew (l := l') (l' := l) ht (by rcases hs.stuck hn hr ho' with e | e <;> simp [e]) f
        (by simp [hs.opens_passed (z l ho)]) y
      exact z l ho ((hs.pending l (n, i) r b ht (hs.stuck hn hr (opener_honest ok (cr ▸ ho)))).2 a r' x y)
  refine ⟨⟨(hl.births _).2 hb, un⟩, fun e => ⟨{ hs with shown := fun β e => ?_ }, { hl with
    bySpoil := fun β e => ?_, byAttempt := fun β a c e => ?_, complete := fun a r' b' w x y => ?_ }, { hm with }⟩⟩
  · rcases e with rfl | e
    · exact ⟨(n, i), r, hn, ht, rfl⟩
    · exact hs.shown β e
  · by_cases x : β = r.blockAt n i b
    · exact .inl x
    · exact .inr (hl.bySpoil β (by simpa [Seen.note, x] using e))
  · by_cases x : β = r.blockAt n i b
    · simp [Seen.note, x] at e
    · exact hl.byAttempt β a c (by simpa [Seen.note, x] using e)
  · have := hl.complete a r' b' w x y
    have x : r'.blockAt a.1 a.2 b' ≠ r.blockAt n i b := fun x => by rw [x, un] at this; cases this
    simpa [Seen.note, x] using this

theorem Inv.showDither (h : Inv C B s) {a} (hn : a.1 ∈ B.spoiled) (ha : a ∈ B.started) (hb : a ∉ B.bared) :
    s.Allows N (.spoilDither a) ∧ ∀ e, Inv C { B with bared := insert a B.bared } (s.note (.spoilDither a) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  refine ⟨⟨(hl.plans a).2 ha, hl.bared ▸ hb, fun e => ?_⟩, fun e => ⟨{ hs with bared := fun a' e => ?_ }, { hl with
    bared := congrArg (insert a) hl.bared }, { hm with }⟩⟩
  · obtain ⟨l, e⟩ := hl.begun a e
    obtain ⟨-, -, -, -, d⟩ := hs.spoiled _ hn
    exact d l e
  · rcases e with rfl | e
    · exact hn
    · exact hs.bared a' e

end MoulinCores
