import RobustTables.Proof.Sound.PreparePlan

/-! # Progress: the items of a batch are made and named -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats}
namespace Make

/-- The states differ in the vault, and in the items of `D`, which may be made and named. -/
structure Soft (D : List Item) (s t : X.State) : Prop where
  stage : t.1.stage = s.1.stage
  spoiled : t.1.spoiled = s.1.spoiled
  chosen : t.1.chosen = s.1.chosen
  summed : t.1.summed = s.1.summed
  names : ∀ y m, s.1.names y = some m → t.1.names y = some m
  others : ∀ y ∉ D, t.1.names (some y) = s.1.names (some y)
  key : t.2.1.desk.book.key = s.2.1.desk.book.key
  mark : t.2.1.desk.book.mark = s.2.1.desk.book.mark
  took : t.2.1.desk.book.took = s.2.1.desk.book.took
  tries : t.2.1.desk.book.tries = s.2.1.desk.book.tries
  counted : t.2.1.desk.book.committed = s.2.1.desk.book.committed
  committed : t.2.1.desk.committed = s.2.1.desk.committed
  answered : t.2.1.answered = s.2.1.answered
  made : ∀ y ∈ t.2.1.desk.book.made, y ∈ s.2.1.desk.book.made ∨ y ∈ D
variable {s t r : X.State} {D D' : List Item}
theorem Soft.of_eq (h : t.1 = s.1) (h' : t.2.1 = s.2.1) : Soft D s t := by
  constructor <;> simp only [h, h', implies_true, imp_self]
  exact fun _ h => .inl h
theorem Soft.trans (h : Soft D s t) (h' : Soft D t r) : Soft D s r :=
  ⟨h'.stage.trans h.stage, h'.spoiled.trans h.spoiled, h'.chosen.trans h.chosen, h'.summed.trans h.summed, fun y m e => h'.names y m (h.names y m e),
    fun y n => (h'.others y n).trans (h.others y n), h'.key.trans h.key, h'.mark.trans h.mark, h'.took.trans h.took, h'.tries.trans h.tries,
    h'.counted.trans h.counted, h'.committed.trans h.committed, h'.answered.trans h.answered, fun y m => (h'.made y m).elim (h.made y) .inr⟩
theorem Soft.mono (h : Soft D s t) (d : D ⊆ D') : Soft D' s t :=
  { h with others := fun y n => h.others y fun m => n (d m), made := fun y m => (h.made y m).imp_right fun m => d m }
theorem of_quiet {u u' : Both' Z} (h : Quiet g Z u u') : Soft D u.2 u'.2 := .of_eq h.front h.held

/-- The call makes the item. -/
inductive For : Call p → Item → Prop
  | nonce (a c) : For (.nonce a c) (.attempt a) | kit (κ c) : For (.kit κ c) (.kit κ) | coin (n) : For (.coin n) (.coin n)
theorem book {x : Call p} {y : Item} (hx : For x y) {B B' : Book p} {V V' : Vault p} {k a} (hk : B.key = some k)
    (h : Path (Vaults key g) (Book.step C C' Q x B) V (a, B') V') : B' = { B with made := insert y B.made } := by
  have same (m : y ∈ B.made) : B = { B with made := insert y B.made } := by rw [Set.insert_eq_of_mem m]
  replace h : Path (Vaults key g) (B.act C C' Q k x) V (a, B') V' := by unfold Book.step at h; rw [hk] at h; exact h
  cases hx <;> simp only [Book.act] at h <;> split at h
  all_goals first
    | (obtain ⟨e, -⟩ := path_pure.1 h; cases e; exact same ‹_›)
    | (obtain ⟨_, -, e⟩ := path_map.1 h; cases e; rfl)
theorem call {x : Call p} {y : Item} (hx : For x y) {k a} (hk : s.2.1.desk.book.key = some k) (h : Plays C C' Q key g (signers x) s a t) :
    Soft [y] s t ∧ y ∈ t.2.1.desk.book.made ∧ t.1 = s.1 := by
  obtain ⟨F, W, V⟩ := s
  obtain ⟨e, h⟩ := (plays_late (by cases hx <;> simp) (by cases hx <;> simp)).1 h
  obtain ⟨a, B, V', h1, h2⟩ := (mem_step_call (by cases hx <;> exact ⟨trivial, trivial⟩)).1 h
  have eB := book hx hk h1
  obtain ⟨F', W', V''⟩ := t
  cases e
  have e : W'.desk = { W.desk with book := B } ∧ W'.answered = W.answered := by
    cases hx <;> cases h2 <;> exact ⟨rfl, rfl⟩
  subst eB
  refine ⟨?_, by rw [e.1]; exact Set.mem_insert _ _, rfl⟩
  constructor <;> simp only [e.1, e.2, implies_true, imp_self]
  exact fun z m => (Set.mem_insert_iff.1 m).symm.imp_right fun e => by simp [e]
theorem aloud' {x : Call p} {y : Item} (hx : For x y) {k N a} (hk : s.2.1.desk.book.key = some k) (h : Plays C C' Q key g (aloud Z x N) s a t) :
    Soft [y] s t ∧ y ∈ t.2.1.desk.book.made ∧ a.2.roots = N.roots ∧ a.2.fixed = N.fixed ∧ t.1 = s.1 := by
  simp only [aloud, path_bind, path_pure] at h
  obtain ⟨a, u, h1, b, u', h2, rfl, rfl⟩ := h
  have e := call hx hk h1; have q := tell_quiet h2
  exact ⟨e.1.trans (of_quiet q), by have := q.held; dsimp only at this; rw [this]; exact e.2.1, q.roots, q.fixed, q.front.trans e.2.2⟩
theorem making' {y : Item} {k N N'} (hk : s.2.1.desk.book.key = some k) (h : Plays C C' Q key g (making Z y N) s N' t) :
    Soft [y] s t ∧ y ∈ t.2.1.desk.book.made ∧ N'.roots = N.roots ∧ N'.fixed = N.fixed ∧ t.1 = s.1 := by
  cases y with
  | coin n => obtain ⟨a, h', rfl⟩ := path_map.1 h; exact aloud' (.coin n) hk h'
  | attempt a =>
    obtain ⟨⟨c, M⟩, u, h1, h2⟩ := path_bind.1 h
    obtain ⟨b, h3, rfl⟩ := path_map.1 h2
    have q := tell_quiet h1; have q' : Soft [.attempt a] s u := of_quiet q
    have e := aloud' (.nonce a c) (q'.key.trans hk) h3
    exact ⟨q'.trans e.1, e.2.1, e.2.2.1.trans q.roots, e.2.2.2.1.trans q.fixed, e.2.2.2.2.trans q.front⟩
  | kit a =>
    obtain ⟨⟨c, M⟩, u, h1, h2⟩ := path_bind.1 h
    obtain ⟨b, h3, rfl⟩ := path_map.1 h2
    have q := tell_quiet h1; have q' : Soft [.kit a] s u := of_quiet q
    have e := aloud' (.kit a c) (q'.key.trans hk) h3
    exact ⟨q'.trans e.1, e.2.1, e.2.2.1.trans q.roots, e.2.2.2.1.trans q.fixed, e.2.2.2.2.trans q.front⟩
theorem naming' {y : Item} {N a} (hm : y ∈ s.2.1.desk.book.made) (hn : s.1.names (some y) = none) (h : Plays C C' Q key g (naming Z (some y) N) s a t) :
    Soft [y] s t ∧ (∃ m, t.1.names (some y) = some m ∧ a.1 = m.slot) ∧ a.2.roots = N.roots ∧ a.2.fixed = insert y N.fixed := by
  obtain ⟨⟨m, M⟩, u, h1, h2⟩ := path_bind.1 h
  obtain ⟨_, u', h2, rfl, rfl⟩ := path_bind.1 h2
  have q := tell_quiet h1; have q' : Soft [y] s u := of_quiet q
  have e : t = (u.1.note u.2.1.desk.book.made (.name (some y) m.1 m.2), u.2) := congrArg Prod.snd (mem_fixed_pure.1 (plays_play.1 h2))
  have c : u.1.names (some y) = none ∧ ∀ z ∈ some y, z ∈ u.2.1.desk.book.made := by
    have f := q.front; have w := q.held; dsimp only at f w
    exact ⟨by rw [f]; exact hn, fun z e => by cases e; rw [w]; exact hm⟩
  rw [Front.note, if_pos c] at e
  subst e
  refine ⟨q'.trans ?_, ⟨m.1, update_self .., rfl⟩, q.roots, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun z n e => ?_, fun z n => update_of_ne (by simpa using n) .., rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h⟩
    exact (update_of_ne (by rintro rfl; rw [c.1] at e; cases e) ..).trans e
  · have f := q.fixed; dsimp only at f ⊢
    rw [f]; ext z; simp [eq_comm, or_comm]
theorem fold {l : List Item} (nd : l.Nodup) {k} {a a' : (Name → X.R.Slot) × X.Net Z.σ} (hk : s.2.1.desk.book.key = some k) (hn : ∀ y ∈ l, s.1.names (some y) = none)
    (h : Plays C C' Q key g (l.foldlM (fun (s : (Name → X.R.Slot) × X.Net Z.σ) y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) a) s a' t) :
    Soft l s t ∧ a'.2.roots = a.2.roots ∧ a.2.fixed ⊆ a'.2.fixed ∧ (∀ y ∈ l, t.1.names (some y) ≠ none ∧ y ∈ a'.2.fixed) ∧
      ∀ n, a'.1 n = if .attempt n ∈ l then (t.1.at' (some (.attempt n))).slot else a.1 n := by
  induction l generalizing s a with
  | nil => obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact ⟨.of_eq rfl rfl, rfl, subset_rfl, fun _ m => (nomatch m), fun _ => by simp⟩
  | cons y l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨b, u, h1, h2⟩ := path_bind.1 h
    obtain ⟨M, w, h0, h1⟩ := path_bind.1 h1
    obtain ⟨⟨c, M'⟩, w', h1, rfl, rfl⟩ := path_bind.1 h1
    obtain ⟨ny, nd⟩ := List.nodup_cons.1 nd
    have e₀ := making' hk h0
    have n₀ : w.1.names (some y) = none := by rw [e₀.2.2.2.2]; exact hn y List.mem_cons_self
    have e₁ := naming' e₀.2.1 n₀ h1
    have e := e₀.1.trans e₁.1
    have i := ih nd (e.key.trans hk) (fun z m => (e.others z (by rintro (_ | ⟨_, ⟨⟩⟩); exact ny m)).trans (hn z (.tail _ m))) h2
    obtain ⟨m, hm, es⟩ := e₁.2.1
    have hm' := i.1.names _ _ hm
    have f : insert y a.2.fixed ⊆ a'.2.fixed := by have := i.2.2.1; dsimp only at this; rwa [e₁.2.2.2, e₀.2.2.2.1] at this
    refine ⟨(e.mono (by simp)).trans (i.1.mono (by simp)), i.2.1.trans (e₁.2.2.1.trans e₀.2.2.1), (Set.subset_insert _ _).trans f, fun z mz => ?_, fun n => ?_⟩
    · rcases List.mem_cons.1 mz with rfl | mz
      exacts [⟨by rw [hm']; simp, f (Set.mem_insert _ _)⟩, i.2.2.2.1 z mz]
    · rw [i.2.2.2.2 n]
      by_cases c₁ : y = .attempt n
      · subst c₁
        rw [if_neg ny, if_pos List.mem_cons_self, Front.at', hm']
        exact (if_pos rfl).trans es
      · simp only [List.mem_cons, Ne.symm c₁, false_or, if_neg c₁]
end Make
open Make

theorem makes_of (_ : Keeps) (_ : KeepsNet) : Makes := by
  intro p X C C' Q ε key g Z fine b u slot u' set fresh h
  have h : Plays C C' Q key g (network C Z (.inr (.make b)) u.1) u.2 (slot, u'.1) u'.2 := (runs_order.1 h).1
  have hn (y) (m : y ∈ X.items b) : u.2.1.names (some y) = none := by_contra fun n => fresh.made y m (set.sane.named y n)
  obtain ⟨e, roots, -, named, slots⟩ := fold (fine.ok.items b).1 set.key hn h
  have own {y b'} (n : b' ≠ b) (m : y ∈ X.items b') : y ∉ X.items b := fun m' =>
    n ((((fine.ok.items b').2 y).1 m).symm.trans (((fine.ok.items b).2 y).1 m'))
  refine ⟨⟨⟨fun b' n f => ⟨fun j => by rw [e.stage]; exact f.stage j, by rw [e.spoiled]; exact f.spoiled, by rw [e.chosen]; exact f.chosen,
      fun y m m' => (e.made y m').elim (f.made y m) (own n m), by rw [e.summed]; exact f.summed, by rw [e.committed]; exact f.committed⟩,
      fun _ _ _ => by rw [e.mark], fun _ _ _ => by rw [e.took], e.answered, fun n i => by unfold Budget at *; rwa [e.tries, e.counted]⟩,
      fun _ _ => congrFun roots _⟩,
    ⟨fun y m => (named y m).1, fun j y m => ?_, by rw [e.committed]; exact fresh.committed, by rw [e.summed]; exact fresh.summed,
      by rw [e.chosen]; exact fresh.chosen, by rw [e.spoiled]; exact fresh.spoiled⟩,
    fun j => by rw [e.stage]; exact fresh.stage j, fun y m => (named y m).2, fun a m => (slots a).trans (if_pos (mem_attempts.1 m))⟩
  rw [e.mark]
  by_contra n
  obtain ⟨m', e'⟩ := Option.ne_none_iff_exists'.1 (set.sane.marked j y n).2.2
  have := set.sane.desk _ _ e'
  rw [hn y m] at this; cases this

end RobustTables.Sound.Batch
