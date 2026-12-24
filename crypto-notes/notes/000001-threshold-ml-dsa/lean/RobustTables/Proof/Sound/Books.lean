import RobustTables.Proof.Sound.Stays

/-! # Progress: the books against the state of the holders

The facts that hold between two steps of the coordinator, and the step of a batch. -/
noncomputable section
namespace RobustTables.Sound.Session
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (key : Key) (g : X.Fixed) (Z : X.Cheats) (next : Books p → Turn p)

/-- The batch has begun. -/
abbrev Begun (B : Books p) (b : Name) : Prop := b ∈ B.batches.map (·.1)
structure Inv (B : Books p) (u : Both' Z) : Prop where
  set : Firm.Set C key g Z u
  blame : B.named ∪ B.late ⊆ C
  events : B.events ≤ #(B.named ∪ B.late)
  failed : ∀ b e, (b, .inl e) ∈ B.batches → e.On C (X.crew b)
  fresh : ∀ b, ¬ Begun B b → Fresh b u.2
  tries : u.2.2.1.desk.book.tries ≤ B.tries
  fixed : ∀ y, Begun B (X.batch y) → y ∈ u.1.fixed
  attempts : ∀ y ∈ B.attempts, y ∈ B.given ∧ ∀ j ∈ X.makers (.attempt y.attempt) \ C,
    u.2.2.1.desk.book.mark j (.attempt y.attempt) = some .free ∧ u.2.2.1.desk.book.took j y.attempt = y.w
  others : ∀ y ∈ B.kits.map Item.kit ++ B.coins.map Item.coin, Begun B (X.batch y) ∧ ∀ j ∈ X.makers y \ C, u.2.2.1.desk.book.mark j y = some .free
  answered : ∀ j n, u.2.2.1.answered j n ≠ none → Begun B (X.batch (.coin n)) ∧ n ∉ B.coins
  given : ∀ y ∈ B.given, Begun B (X.batch (.attempt y.attempt))
  once : ∀ y ∈ B.given, ∀ y' ∈ B.given, y.attempt = y'.attempt → y = y'
  joined : ∀ b x, (b, .inr x) ∈ B.batches → ∃ K : Finset Name, x.map (·.attempt) = (X.attempts b).filter (· ∉ K) ∧ ∃ B', next B' = .batch b #K
  lists : ∀ y ∈ B.lists, (∀ x ∈ .coin y.1.coin :: y.1.items, x ∈ u.2.2.1.desk.book.made) ∧ y.2.2.Sound C g.hash key u.2.2.2 y.1 y.2.1
  listed : ∀ y ∈ B.lists, ∀ x ∈ y.1.positions, (⟨x.attempt, y.2.1 x.attempt, x.commit⟩ : Stock) ∈ B.given
  clean : ∀ y ∈ B.given, let m := g.honest C' key u.2.1 u.2.2.2 y.attempt; Clean C u.1 y.attempt m → y = X.stocked key.1.2 y.attempt m

variable {C C' key g Z next} {B : Books p} {u u' : Both' Z} {ε : ℝ}
theorem made_of_fixed (s : Firm.Set C key g Z u) {y : Item} (h : y ∈ u.1.fixed) : y ∈ u.2.2.1.desk.book.made := s.sane.named y (s.net.fixed y h).2
/-- An event on active cheaters keeps the blame on cheaters, and adds a party. -/
theorem suffer {e : Event p} {S : Finset p.Party} (h : e.On C S) (hS : S ⊆ B.active) (blame : B.named ∪ B.late ⊆ C) (ev : B.events ≤ #(B.named ∪ B.late)) :
    (B.suffer e).named ∪ (B.suffer e).late ⊆ C ∧ (B.suffer e).events ≤ #((B.suffer e).named ∪ (B.suffer e).late) := by
  have e1 : (B.suffer e).named ∪ (B.suffer e).late = B.named ∪ B.late ∪ e.all := by
    ext j; simp only [Books.suffer, Event.all, mem_union, mem_sdiff]; tauto
  rw [e1]
  refine ⟨union_subset blame fun j hj => (mem_inter.1 (h.2 hj)).2, ?_⟩
  obtain ⟨j, hj⟩ := h.1
  have : j ∉ B.named ∪ B.late := (mem_sdiff.1 (hS (mem_inter.1 (h.2 hj)).1)).2
  exact (Nat.succ_le_succ ev).trans (card_lt_card ⟨subset_union_left, fun s => this (s (mem_union_right _ hj))⟩)
/-- The Commit of honest code stays once the attempt is named. -/
theorem honest_later (s : Firm.Set C key g Z u) (l : Later u.2 u'.2) {a : Name} (h : .attempt a ∈ u.1.fixed) :
    g.honest C' key u'.2.1 u'.2.2.2 a = g.honest C' key u.2.1 u.2.2.2 a := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (s.net.fixed _ h).2
  funext j
  simp only [Fixed.honest, Fixed.truth, Front.at', hm, l.names _ _ hm, l.nonces a (made_of_fixed s h)]
theorem clean_congr {σ : Type} {N N' : X.Net σ} {a : Name} (h : N'.roots (X.batch (.attempt a)) = N.roots (X.batch (.attempt a))) (m) :
    Clean C N' a m ↔ Clean C N a m := by simp only [Clean, h]
theorem mem_attempts (ok : X.Ok ε) {a b : Name} : a ∈ X.attempts b ↔ X.batch (.attempt a) = b := by
  rw [← (ok.items b).2, Firm.attempts, List.mem_filterMap]
  exact ⟨fun ⟨y, h, e⟩ => by cases y <;> simp_all, fun h => ⟨_, h, rfl⟩⟩
theorem nodup_attempts (ok : X.Ok ε) (b : Name) : (X.attempts b).Nodup :=
  (ok.items b).1.filterMap fun y y' a h h' => by cases y <;> cases y' <;> simp_all

/-- What each end of a batch keeps. -/
theorem Inv.apart (i : Inv C C' key g Z next B u) {b : Name} (new : ¬ Begun B b) (s : Firm.Set C key g Z u') (l : Later u.2 u'.2) (a : Apart Z b u u') :
    (∀ y ∈ B.attempts, y ∈ B.given ∧ ∀ j ∈ X.makers (.attempt y.attempt) \ C,
      u'.2.2.1.desk.book.mark j (.attempt y.attempt) = some .free ∧ u'.2.2.1.desk.book.took j y.attempt = y.w) ∧
    (∀ y ∈ B.kits.map Item.kit ++ B.coins.map Item.coin, Begun B (X.batch y) ∧ ∀ j ∈ X.makers y \ C, u'.2.2.1.desk.book.mark j y = some .free) ∧
    (∀ y ∈ B.lists, (∀ x ∈ .coin y.1.coin :: y.1.items, x ∈ u'.2.2.1.desk.book.made) ∧ y.2.2.Sound C g.hash key u'.2.2.2 y.1 y.2.1) ∧
    ∀ y ∈ B.given, let m := g.honest C' key u'.2.1 u'.2.2.2 y.attempt; Clean C u'.1 y.attempt m → y = X.stocked key.1.2 y.attempt m := by
  have ne {y} (h : Begun B (X.batch y)) : X.batch y ≠ b := fun e => new (e ▸ h)
  refine ⟨fun y hy => ⟨(i.attempts y hy).1, fun j hj => ?_⟩, fun y hy => ⟨(i.others y hy).1, fun j hj => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have := ne (i.given y (i.attempts y hy).1)
    rw [a.mark j _ this, a.took j _ this]; exact (i.attempts y hy).2 j hj
  · rw [a.mark j _ (ne (i.others y hy).1)]; exact (i.others y hy).2 j hj
  · exact ⟨fun x hx => l.made ((i.lists y hy).1 x hx), (i.lists y hy).2.kept (l.kept (i.lists y hy).1)⟩
  · rw [honest_later i.set l (i.fixed _ (i.given y hy))]
    intro m c; exact i.clean y hy ((clean_congr (a.roots _ (ne (i.given y hy))) _).1 c)

/-- One batch. -/
theorem Inv.batch (k : Keeps) (k' : KeepsNet) (pr : Prepares) (fine : X.Fine C C' ε) {Q : ℕ} (i : Inv C C' key g Z next B u) {b size r}
    (nx : next B = .batch b size) (ad : B.Admits X Q (.batch b size)) (h : Runs C C' Q key g Z (prepare key.1.2 b size).run u r u') :
    Inv C C' key g Z next (B.afterBatch X b r) u' := by
  obtain ⟨new, crew, sz, cap⟩ := ad
  obtain ⟨s, l, fx, -⟩ := i.set.runs k k' fine h
  obtain ⟨a, tr, fb, res⟩ := pr p X C C' Q ε key g Z fine b size u r u' i.set (i.fresh b new) sz ((Nat.add_le_add_right i.tries _).trans cap) h
  obtain ⟨a1, a2, a3, a4⟩ := i.apart new s l a
  have fresh (b') (h : ¬ (b' = b ∨ Begun B b')) : Fresh b' u'.2 := a.fresh b' (fun e => h (.inl e)) (i.fresh b' fun e => h (.inr e))
  have fixed (y) (h : X.batch y = b ∨ Begun B (X.batch y)) : y ∈ u'.1.fixed :=
    h.elim (fun e => fb y (((fine.ok.items b).2 y).2 e)) fun e => fx (i.fixed y e)
  have tries := tr.trans (Nat.add_le_add_right i.tries _)
  cases r with
  | error e =>
    have beg (b') : Begun (B.afterBatch X b (.error e)) b' ↔ b' = b ∨ Begun B b' := List.mem_cons
    have sf := suffer res crew i.blame i.events
    exact ⟨s, sf.1, sf.2, fun b' e' h => (List.mem_cons.1 h).elim (fun h => by cases h; exact res) (i.failed b' e'), fun b' h => fresh b' (mt (beg b').2 h), tries,
      fun y h => fixed y ((beg _).1 h), a1, fun y hy => ⟨(beg _).2 (.inr (a2 y hy).1), (a2 y hy).2⟩,
      fun j n h => ⟨(beg _).2 (.inr (i.answered j n (a.answered ▸ h)).1), (i.answered j n (a.answered ▸ h)).2⟩, fun y hy => (beg _).2 (.inr (i.given y hy)), i.once,
      fun b' x h => (List.mem_cons.1 h).elim (fun h => by cases h) (i.joined b' x), a3, i.listed, a4⟩
  | ok x =>
    have beg (b') : Begun (B.afterBatch X b (.ok x)) b' ↔ b' = b ∨ Begun B b' := List.mem_cons
    have giv (y) : y ∈ (B.afterBatch X b (.ok x)).given ↔ y ∈ x ∨ y ∈ B.given := List.mem_append
    obtain ⟨K, hK, hx⟩ := res.audited
    have bx {y} (h : y ∈ x) : X.batch (.attempt y.attempt) = b :=
      (mem_attempts fine.ok).1 (List.mem_of_mem_filter (hx ▸ List.mem_map_of_mem h))
    have own {y} (h : y ∈ X.items b) (n : ∀ a, y ≠ .attempt a) :
        Begun (B.afterBatch X b (.ok x)) (X.batch y) ∧ ∀ j ∈ X.makers y \ C, u'.2.2.1.desk.book.mark j y = some .free := by
      have e := ((fine.ok.items b).2 y).1 h
      exact ⟨(beg _).2 (.inl e), fun j hj => res.others y h n j (by rwa [makers, e] at hj)⟩
    refine ⟨s, i.blame, i.events, fun b' e' h => (List.mem_cons.1 h).elim (fun h => by cases h) (i.failed b' e'), fun b' h => fresh b' (mt (beg b').2 h), tries,
      fun y h => fixed y ((beg _).1 h), fun y hy => ?_, fun y hy => ?_, fun j n h => ?_, fun y hy => ?_, fun y hy y' hy' e => ?_, fun b' x' h => ?_, a3,
      fun y hy z hz => (giv _).2 (.inr (i.listed y hy z hz)), fun y hy => ((giv y).1 hy).elim (res.clean y) (a4 y)⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact ⟨(giv y).2 (.inr (a1 y hy).1), (a1 y hy).2⟩
      · exact ⟨(giv y).2 (.inl hy), fun j hj => res.attempts y hy j (by rwa [makers, bx hy] at hj)⟩
    · simp only [Books.afterBatch, List.map_append, List.mem_append, List.mem_map, List.mem_filterMap] at hy
      rcases hy with (⟨κ, h, rfl⟩ | ⟨κ, ⟨z, h, e⟩, rfl⟩) | ⟨n, h, rfl⟩ | ⟨n, ⟨z, h, e⟩, rfl⟩
      · exact (a2 _ (List.mem_append_left _ (List.mem_map_of_mem h))).imp_left fun h => (beg _).2 (.inr h)
      · cases z <;> cases e; exact own h (by simp)
      · exact (a2 _ (List.mem_append_right _ (List.mem_map_of_mem h))).imp_left fun h => (beg _).2 (.inr h)
      · cases z <;> cases e; exact own h (by simp)
    · obtain ⟨h1, h2⟩ := i.answered j n (a.answered ▸ h)
      refine ⟨(beg _).2 (.inr h1), fun hn => ?_⟩
      rcases List.mem_append.1 hn with hn | hn
      · exact h2 hn
      · obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 hn
        cases z <;> cases e
        exact new (((fine.ok.items b).2 _).1 hz ▸ h1)
    · exact (beg _).2 (((giv y).1 hy).imp bx (i.given y))
    · rcases (giv y).1 hy with h | h <;> rcases (giv y').1 hy' with h' | h'
      · exact List.inj_on_of_nodup_map (hx ▸ (nodup_attempts fine.ok b).filter _) h h' e
      · exact (new (bx h ▸ e ▸ i.given y' h')).elim
      · exact (new (bx h' ▸ e ▸ i.given y h)).elim
      · exact i.once y h y' h' e
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact ⟨K, hx, B, hK ▸ nx⟩
      · exact i.joined b' x' h

end RobustTables.Sound.Session
