import MoulinHelped.Adaptive.Proof.SplitPlan
/-! # The events read the honest testers alone -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Fit Root Hidden dealt errors Dirty4 Dirty8)
variable {G : Setup} {g : Oracles} {t : Task G} {E E' : Party G → OutputShares} {s s' s'' : State G} {no k of : ℕ} {x : Rec} {sm v : Vals}
  {j : Party G} {D F : Finset (Party G)}

/-- The testers of t that are honest for b. -/
abbrev honestFor (b : Bad) (t : Task G) : Finset (Party G) := t.testers \ @Setup.corrupt b G
theorem honestFor_of (D : Finset (Party G)) (t : Task G) : honestFor (Bad.of D) t = t.testers \ D := by rw [honestFor, corrupt_of]

section
variable {b b' : Bad} (h : honestFor b t = honestFor b' t) (e : ∀ j ∈ honestFor b t, E j = E' j)
include h e
theorem totT_congr : @Crowd.totT b G (crowd t E) = @Crowd.totT b' G (crowd t E') := by
  show through G.point (((honestFor b t).sort (· ≤ ·)).take _).toFinset E 0 = through G.point (((honestFor b' t).sort (· ≤ ·)).take _).toFinset E' 0
  rw [← h]
  unfold through
  exact sum_congr rfl fun j hj => by rw [e j ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)))]; rfl
theorem coin_congr : @Crowd.r b G (crowd t E) = @Crowd.r b' G (crowd t E') := by
  show wide (entryCoin _ (@Crowd.totT b G (crowd t E))) = wide (entryCoin _ (@Crowd.totT b' G (crowd t E')))
  rw [totT_congr h e]; rfl
omit h in
theorem dealt_congr : ∀ j ∈ honestFor b t, dealt (crowd t E) j = dealt (crowd t E') j := fun j hj => by
  show cat _ (E j .keyMask) (E j .tagTest) = cat _ (E' j .keyMask) (E' j .tagTest)
  rw [e j hj]
theorem fitted_congr (f : ℕ) : Tags.Fitted G.point (honestFor b t) f (dealt (crowd t E)) ↔ Tags.Fitted G.point (honestFor b' t) f (dealt (crowd t E')) := by
  rw [← h]
  exact exists_congr fun c => forall₂_congr fun j hj => by rw [dealt_congr e j hj]
theorem fit_congr : @Fit b G (crowd t E) ↔ @Fit b' G (crowd t E') := or_congr Iff.rfl (fitted_congr h e _)
theorem hidden_congr (f : ℕ) (r : Tags.Elt) :
    Hidden G.point (honestFor b t) f (dealt (crowd t E)) r ↔ Hidden G.point (honestFor b' t) f (dealt (crowd t E')) r := by
  refine and_congr (not_congr (fitted_congr h e f)) ?_
  rw [← h]
  exact exists_congr fun c => forall₂_congr fun j hj => by rw [dealt_congr e j hj]
theorem flaw_congr : @flaw G b t E x sm v = @flaw G b' t E' x sm v := by
  unfold flaw; rw [totT_congr h e]
theorem misses_congr : @Misses G b k t E x sm v ↔ @Misses G b' k t E' x sm v := by
  unfold Misses
  dsimp only
  rw [flaw_congr h e, totT_congr h e, coin_congr h e]
  split_ifs
  exacts [or_congr (and_congr (fit_congr h e) Iff.rfl) (and_congr Iff.rfl (hidden_congr h e _ _)), Iff.rfl, Iff.rfl]
/-- Fewer corrupt parties outside the testers, and more records. -/
theorem Some.mono (sub : @Setup.corrupt b' G ⊆ @Setup.corrupt b G)
    (born : ∀ D, @Setup.corrupt b G ⊆ D → ∀ v, BornAt D s of v → BornAt D s' of v) (p : @Some G b s k t E of x sm) : @Some G b' s' k t E' of x sm := by
  unfold Some at p ⊢
  split_ifs at p ⊢
  · rw [← totT_congr h e]; exact (misses_congr h e).1 p
  · obtain ⟨D, c, bears, v, bv, m⟩ := p
    exact ⟨D, sub.trans c, bears, v, born D c v bv, (misses_congr h e).1 m⟩
/-- Fewer corrupt parties outside the testers, and fewer records. -/
theorem Each.mono (sub : @Setup.corrupt b' G ⊆ @Setup.corrupt b G)
    (born : ∀ D, @Setup.corrupt b G ⊆ D → ∀ v, BornAt D s' of v → BornAt D s of v) (p : @Each G b s k t E of x sm) : @Each G b' s' k t E' of x sm := by
  unfold Each at p ⊢
  split_ifs at p ⊢
  · rw [← totT_congr h e]; exact (misses_congr h e).1 p
  · obtain ⟨D, c, bears, m⟩ := p
    exact ⟨D, sub.trans c, bears, fun v bv => (misses_congr h e).1 (m v (born D c v bv))⟩
omit e in
theorem all_congr : @All G b s no t k of x sm ↔ @All G b' s no t k of x sm := by
  show (∀ j ∈ honestFor b t, _) ↔ ∀ j ∈ honestFor b' t, _
  rw [h]
omit e in
theorem unsent_congr : @Unsent G b s no t k ↔ @Unsent G b' s no t k := by
  show (∀ a ∈ s.runs, a.party ∈ honestFor b t → _) ↔ ∀ a ∈ s.runs, a.party ∈ honestFor b' t → _
  rw [h]
end
theorem born_congr {b b' : Bad} (h : @Setup.corrupt b G = @Setup.corrupt b' G) : @Born G b s of v ↔ @Born G b' s of v := by
  have e (t : Task G) : honestFor b t = honestFor b' t := by rw [honestFor, h]
  refine exists₄_congr fun no ρ x sm => and_congr Iff.rfl (and_congr (all_congr (e _)) ?_)
  rw [totT_congr (e _) fun _ _ => rfl]

section
variable [Bad]
theorem born_self : BornAt G.corrupt s of v ↔ Born s of v := born_congr (corrupt_of _)
theorem misses_points (e : ∀ j ∈ t.testers \ G.corrupt, E j = E' j) : Misses k t E x sm v ↔ Misses k t E' x sm v := misses_congr rfl e
theorem some_points (e : ∀ j ∈ t.testers \ G.corrupt, E j = E' j) : Some s k t E of x sm ↔ Some s k t E' of x sm :=
  ⟨Some.mono rfl e subset_rfl fun _ _ _ => id, Some.mono rfl (fun j hj => (e j hj).symm) subset_rfl fun _ _ _ => id⟩
theorem each_points (e : ∀ j ∈ t.testers \ G.corrupt, E j = E' j) : Each s k t E of x sm ↔ Each s k t E' of x sm :=
  ⟨Each.mono rfl e subset_rfl fun _ _ _ => id, Each.mono rfl (fun j hj => (e j hj).symm) subset_rfl fun _ _ _ => id⟩
theorem All.has (h : All s no t k of x sm) : ∀ j ∈ t.testers \ G.corrupt, Has s no j := fun j hj =>
  let ⟨b, hb, e1, e2, _⟩ := h j hj; ⟨b, hb, e1, e2⟩
end
theorem All.mono (sub : F ⊆ D) (h : @All G (Bad.of F) s no t k of x sm) : @All G (Bad.of D) s no t k of x sm := fun j hj =>
  h j (by rw [corrupt_of] at hj ⊢; exact sdiff_subset_sdiff subset_rfl sub hj)

/-! ## The tests on a reply -/
theorem take_iff [Bad] {a : OnlineRun G} {tags : List (Tag G)} {r p P} : a.take tags (fun _ => False) r p = some (.inr P) ↔
    ∃ q u, a.wait = some q ∧ a.log.head? = some u ∧ let l := if u.1.spread then p.received false else r.list
      ¬ (u.1.lists ∧ l a.party ≠ u.2.entry a.party) ∧ (∀ j ∈ u.1.echo.erase a.party, j ∉ p.spoiled ∧
        (j ∉ G.corrupt → ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l j)) ∧ P = q r l := by
  unfold Run.take
  rcases a.wait with _ | q
  · simp
  rcases a.log.head? with _ | ⟨f, m⟩
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, exists_and_left, exists_eq_left']
  generalize (if f.spread = true then p.received false else r.list) = l
  split_ifs with c
  · exact iff_of_false nofun fun h => h.1 c
  rw [and_iff_right c]
  generalize e : Finset.min (α := Party G) _ = o
  rcases o with _ | o
  · have := filter_eq_empty_iff.1 (min_eq_top.1 e)
    refine ⟨fun h => ⟨fun j hj => ?_, (Sum.inr.inj h).symm⟩, fun h => congrArg Sum.inr h.2.symm⟩
    have := not_or.1 (this hj)
    exact ⟨this.1, fun hc => by_contra fun n => this.2 ⟨hc, .inr fun τ hτ y => n ⟨τ, hτ, y⟩⟩⟩
  · refine iff_of_false nofun fun h => ?_
    obtain ⟨hj, bad⟩ := mem_filter.1 (mem_of_min e)
    exact bad.elim (h.1 o hj).1 fun y => y.2.elim id fun n => let ⟨τ, hτ, u⟩ := (h.1 o hj).2 y.1; n τ hτ u
/-- A reply that passes at b passes at b', if b' has more corrupt parties and tags' holds the tags of the parties that are honest for b'. -/
theorem take_more {a : OnlineRun G} {b b' : Bad} {tags tags' : List (Tag G)} {r p P}
    (sub : @Setup.corrupt b G ⊆ @Setup.corrupt b' G) (more : ∀ τ ∈ tags, τ.1 ∉ @Setup.corrupt b' G → τ ∈ tags')
    (h : @Run.take b G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr P)) :
    @Run.take b' G _ _ _ _ _ a tags' (fun _ => False) r p = some (.inr P) := by
  obtain ⟨q, u, h1, h2, h3, h4, h5⟩ := (@take_iff G b a tags r p P).1 h
  refine (@take_iff G b' a tags' r p P).2 ⟨q, u, h1, h2, h3, fun j hj => ⟨(h4 j hj).1, fun c => ?_⟩, h5⟩
  obtain ⟨τ, hτ, y⟩ := (h4 j hj).2 fun y => c (sub y)
  exact ⟨τ, more τ hτ (y.1 ▸ c), y⟩
theorem take_mono {a : OnlineRun G} {tags : List (Tag G)} {r p P} (sub : F ⊆ D)
    (h : @Run.take (Bad.of F) G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr P)) :
    @Run.take (Bad.of D) G _ _ _ _ _ a tags (fun _ => False) r p = some (.inr P) :=
  take_more (by rwa [corrupt_of, corrupt_of]) (fun _ h _ => h) h
section
variable [Bad] {m : Shot G} {a : OnlineRun G} {y : Step}
theorem coming_iff : coming g s m = some (a, y) ↔ s.runs[m.1]? = some a ∧ ∃ P f q,
    a.take s.tags (fun _ => False) m.2.1 m.2.2 = some (.inr P) ∧ P.head g = .send f q ∧ f.step = y := by
  unfold coming
  rcases s.runs[m.1]? with _ | b
  · simp
  simp only [Option.bind_some, Option.some.injEq]
  constructor
  · intro h
    split at h
    · rename_i P hP
      split at h
      · rename_i f q hf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨rfl, P, f, q, hP, hf, rfl⟩
      · cases h
    · cases h
  · rintro ⟨rfl, P, f, q, h1, h2, rfl⟩
    simp only [h1, h2]
/-- The steps that follow on a reply that passes. -/
theorem take_steps {r p P} (h : a.take s.tags (fun _ => False) r p = some (.inr P)) : ∃ q u, a.wait = some q ∧ a.log.head? = some u ∧
    P = q r (if u.1.spread then p.received false else r.list) :=
  let ⟨q, u, h1, h2, _, _, h5⟩ := take_iff.1 h; ⟨q, u, h1, h2, h5⟩
theorem coming_would (h : coming g s m = some (a, y)) : s.runs[m.1]? = some a ∧ would g a m.2.1 m.2.2 = some y := by
  obtain ⟨h1, P, f, q, h2, h3, rfl⟩ := coming_iff.1 h
  obtain ⟨q', u, e1, e2, rfl⟩ := take_steps h2
  exact ⟨h1, by simp only [would, e1, e2, Option.bind_some, h3]⟩
theorem Strikes.tries {I} (h : Strikes g s k I m) : Tries g s k I m := by
  obtain ⟨a, of, x, sm, c, seat, test, sid, un, -⟩ := h
  obtain ⟨h1, h2⟩ := coming_would c
  exact ⟨a, h1, test, sid, un a (List.mem_of_getElem? h1) seat rfl, of, x, sm, h2⟩
end
theorem coming_mono {m : Shot G} {y} (sub : F ⊆ D) (h : @coming G g (Bad.of F) s m = some y) : @coming G g (Bad.of D) s m = some y := by
  obtain ⟨h1, P, f, q, h2, h3⟩ := (@coming_iff G g s (Bad.of F) m y.1 y.2).1 h
  exact (@coming_iff G g s (Bad.of D) m y.1 y.2).2 ⟨h1, P, f, q, take_mono sub h2, h3⟩

/-! ## States that grow -/
theorem Grows.refl (s : State G) : Grows s s := ⟨fun a ha => ⟨a, ha, rfl, rfl, rfl, fun _ => id⟩, fun _ _ _ => rfl⟩
theorem Grows.has (h : Grows s s') (p : Has s no j) : Has s' no j :=
  let ⟨a, ha, e1, e2⟩ := p; let ⟨a', ha', f1, f2, _⟩ := h.runs a ha; ⟨a', ha', f1.trans e1, f2.trans e2⟩
theorem Grows.trans (h : Grows s s') (h' : Grows s' s'') : Grows s s'' := by
  refine ⟨fun a ha => ?_, fun no j p => (h'.points no j (h.has p)).trans (h.points no j p)⟩
  obtain ⟨a', ha', e1, e2, e3, e4⟩ := h.runs a ha
  obtain ⟨a'', ha'', f1, f2, f3, f4⟩ := h'.runs a' ha'
  exact ⟨a'', ha'', f1.trans e1, f2.trans e2, f3.trans e3, List.Subset.trans e4 f4⟩
theorem Sent.mono {a a' : OnlineRun G} (h : Sent a k of x sm) (sub : a.log ⊆ a'.log) : Sent a' k of x sm :=
  let ⟨y, hy, e⟩ := h; ⟨y, sub hy, e⟩
section
variable [Bad]
theorem All.grows (h : Grows s s') (p : All s no t k of x sm) : All s' no t k of x sm := fun j hj => by
  obtain ⟨a, ha, e1, e2, e3, e4⟩ := p j hj
  obtain ⟨a', ha', f1, f2, f3, f4⟩ := h.runs a ha
  exact ⟨a', ha', f1.trans e1, f2.trans e2, f3.trans e3, e4.mono f4⟩
theorem Born.grows (h : Grows s s') (p : Born s of v) : Born s' of v := by
  obtain ⟨no, ρ, x, sm, ne, all, rfl⟩ := p
  exact ⟨no, ρ, x, sm, ne, all.grows h, congrArg x (totT_congr rfl fun j hj => (h.points no j (all.has j hj)).symm)⟩
end
theorem BornAt.grows (h : Grows s s') (p : BornAt D s of v) : BornAt D s' of v := @Born.grows G s s' of v (Bad.of D) h p
theorem Broken.grows [Bad] (h : Grows s s') (p : Broken s) : Broken s' := by
  obtain ⟨a, ha, seat, test, k, hk, of, x, sm, sent, all, miss⟩ := p
  obtain ⟨a', ha', e1, e2, e3, e4⟩ := h.runs a ha
  refine ⟨a', ha', by rw [e1, e3]; exact seat, by unfold Testing; rw [e3]; exact test, k, hk, of, x, sm, sent.mono e4, ?_⟩
  rw [e2, e3]
  exact ⟨all.grows h, Some.mono rfl (fun j hj => (h.points _ j (all.has j hj)).symm) subset_rfl (fun _ _ _ => BornAt.grows h) miss⟩
end MoulinHelped.Adaptive.Rift
