import RobustTables.Witness.Run.Play

/-! # The run for `u`: the ends of the script of a coordinator -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {r : Rules} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {b : Name} {w : World Y C} {ε : ℝ} {μ : Y.Masks} {G : Y.Ground}
  {K : p.Party → Finset Name} {K₀ : Finset Name} {u : Y.Sight}

variable (r C U ε b K K₀) in
/-- The premises of the script: no preparer is corrupt, words and the tally are in use, and the chain reads `K₀` at each party. -/
structure Serves (Y : X.Course) : Prop where
  (fine : X.Fine C U.1 ε) (ok : Y.Ok) (free : ∀ j ∈ X.crew b, j ∉ C) (word : r.word) (tally : r.tally)
  (sub : ∀ j, K j ⊆ (X.attempts b).toFinset) (chain : ∀ j, (if r.chain then K j else ∅) = K₀)
theorem Kept.stands (h : Kept key b μ G w) {j} (e : (own b w j).2.2 = .ready) : Stands w.1.1 w.1.2.1 j b (blankKnown Y) (blankOffer Y, μ) := ⟨h.known, h.offers, e⟩

/-! ## The tally -/
theorem Passed.step {D j s T T' br τ τ'} (h : Passed (Y := Y) (C := C) b K D ((s, T, br), τ)) (new : j ∉ D) (ready : s.1.stage j b = .ready) (sub : K j ⊆ (X.attempts b).toFinset) {B : Prop}
    (hB : B ↔ ∃ K₁ ∈ s.1.chosen b, K₁ ≠ K j) : Passed (Y := Y) (C := C) b K (insert j D) (((s.1.note ∅ (.pass j b (K j)), s.2), T', br ∨ B), τ') := by
  obtain ⟨first, done, broken⟩ := h
  dsimp only at first done broken
  have other {l} (hl : l ∈ D) : l ≠ j := fun e => new (e ▸ hl)
  by_cases c : ∀ K' ∈ s.1.chosen b, K' = K j
  · have same {l} (hl : l ∈ D) : s.1.chosen b = some (K j) := by
      obtain ⟨K', e⟩ := Option.ne_none_iff_exists'.1 (done l hl).1
      rw [e, c K' e]
    simp only [Front.note, if_pos (And.intro ready (And.intro sub c))]
    refine ⟨fun K₁ e => ⟨j, mem_insert_self _ _, by simpa using e⟩, fun l hl => ⟨by simp, fun e => ?_⟩, ?_⟩
    · rcases mem_insert.1 hl with rfl | hl
      · simp [Front.move]
      · simpa [Front.move, other hl] using (done l hl).2 ((same hl).trans (by simpa using e))
    · simp only [update_self, hB, broken, mem_insert, exists_eq_or_imp, ne_eq, not_true, false_or]
      exact ⟨fun h => h.elim (fun ⟨l, hl, e⟩ => ⟨l, hl, same hl ▸ e⟩) fun ⟨K', e, ne⟩ => (ne (c K' e)).elim, fun ⟨l, hl, e⟩ => .inl ⟨l, hl, (same hl).symm ▸ e⟩⟩
  · simp only [Front.note, if_neg (fun h : _ ∧ _ ∧ _ => c h.2.2)]
    obtain ⟨K', e, ne⟩ : ∃ K', s.1.chosen b = some K' ∧ K' ≠ K j := by simpa using c
    refine ⟨fun K₁ e => (first K₁ e).imp fun l h => ⟨mem_insert_of_mem h.1, h.2⟩, fun l hl => ?_, ⟨fun _ => ⟨j, mem_insert_self _ _, by simpa [e] using ne⟩,
      fun _ => .inr (hB.2 ⟨K', e, ne⟩)⟩⟩
    rcases mem_insert.1 hl with rfl | hl
    exacts [⟨by simp [e], fun x => (ne (Option.some.inj (e.symm.trans x))).elim⟩, done l hl]
theorem note_pass (F : X.Front) (j b K) : (F.note ∅ (.pass j b K)).names = F.names ∧ ∀ l ≠ j, (F.note ∅ (.pass j b K)).stage l = F.stage l := by
  simp only [Front.note]; split_ifs
  exacts [⟨rfl, fun l h => update_of_ne h _ _⟩, ⟨rfl, fun _ _ => rfl⟩]
theorem tally_ends (S : Serves C r U b ε K K₀ Y) (served : Served C U G b E.w u) (len : u.said.length = Sight.rounds Y b) {h : p.Party → Option Y.Dg}
    (kept : Kept key b μ G w) (none' : Passed b K ∅ w) (sat : ∀ j ∈ X.crew b, ∃ salt, h j = some (E.hash (.commit u.last j (entered C U G b E.t u j) salt)) ∧
      own b w j = (some (naming (K j) u, .committed), update (fun _ => none) u.last
        (some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, salt, none, False, False, False⟩), .ready)) :
    Ends r U N key E (fun _ w => Passed b K (X.crew b) w) (tally b u.last h) w := by
  choose! σ hσ sat using sat
  obtain ⟨first, -, zero⟩ := served_passes S.fine S.ok served len
  have pos : 0 < u.said.length := by rw [len, Sight.rounds]; cases Y.blocks b <;> simp
  obtain ⟨⟨s, T, br⟩, τ⟩ := w
  refine ends_seq (on_ask (z := .inr (.root u.last fun j => if j ∈ X.crew b then h j else none)) nofun ?_)
  generalize hρ : (E.g (.inr (.root u.last fun j => if j ∈ X.crew b then h j else none)) : Y.Dg) = ρ
  let A (j) (o : Option (Y.Sight × Phase) × (Y.Dg → Option (Y.tallying C).commits.Seat) × Firm.Stage) : Prop := o.1 = some (naming (K j) u, .committed) ∧
    (∃ full, o.2.1 u.last = some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, σ j, some ρ, False, False, full⟩) ∧ o.2.2 = .ready
  refine ends_then (sweep (I := fun _ w => Kept key b μ G w ∧ Passed b K ∅ w) (A := fun j o => o = (some (naming (K j) u, .committed), update (fun _ => none) u.last
    (some ⟨⟨X.crew b, univ, u.name⟩, entered C U G b E.t u j, σ j, none, False, False, False⟩), .ready))
    (B := fun j x o => x = some (entered C U G b E.t u j, σ j) ∧ A j o) ?_ ⟨kept, none'⟩ sat) ?_
  · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
    have seat := congrArg (·.2.1 u.last) o
    simp only [update_self] at seat
    refine on_root (u := naming (K j) u) (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) seat ⟨rfl, id⟩ ?_
    refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, n.first, n.done, n.broken⟩, ⟨rfl, congrArg (·.1) o, ⟨τ.Others u.last (X.crew b) j, ?_⟩, congrArg (·.2.2) o⟩, fun l hl => own_seat hl⟩
    simp [own, Committing.State.put, naming]
  rintro e w ⟨⟨kept, none'⟩, got⟩
  refine ends_then (sweep (I := fun D w => Kept key b μ G w ∧ Passed b K D w) (A := A) (B := fun _ _ _ => True) ?_ ⟨kept, none'⟩ fun j hj => (got j hj).2)
    fun _ _ h => ends_pure h.1.2
  rintro D ⟨⟨s, T, br⟩, τ⟩ j hj new ⟨k, n⟩ ⟨run, ⟨full, seat⟩, ready⟩
  have L {l} (hl : l ∈ X.crew b) : (e l).getD 0 = (entered C U G b E.t u l, σ l) := by rw [(got l hl).1]; rfl
  refine on_list (k.stands ready) run seat rfl ⟨id, id⟩ (L hj) (hρ.symm.trans (congrArg (fun x => E.hash (.root u.last x)) (funext fun l => ?_)))
    ((sum_congr rfl fun l hl => by rw [L hl]).trans (zero E.t)) ?_
  · dsimp only; split_ifs with hl
    exacts [by rw [L hl]; exact hσ l hl, rfl]
  · simp only [closing, served.named pos]
    refine ⟨⟨⟨k.known, k.offers, Eq.trans ?_ k.ground, k.string, k.true⟩, n.step new ready (S.sub j) ?_⟩, trivial, fun l hl => (own_seat hl).trans ((own_put hl).trans ?_)⟩
    · simp only [groundOf, Front.at', (note_pass ..).1]
    · rw [Breaks, served.named pos, (same_naming _ _).first]
      exact or_iff_right fun ⟨a, ha, ne⟩ => ne ((first a ha).trans (k.true a ha).symm)
    · simp only [own, (note_pass s.1 j b (K j)).2 l hl]

/-! ## The rounds -/
/-- All preparers stand on the view `u` and wait for a reply. -/
def Talking (key : Key) (b : Name) (μ : Y.Masks) (G : Y.Ground) (K : p.Party → Finset Name) (u : Y.Sight) (w : World Y C) : Prop :=
  (Kept key b μ G w ∧ Passed b K ∅ w) ∧ ∀ j ∈ X.crew b, own b w j = (some (naming (K j) u, .talking), fun _ => none, .ready)
theorem rounds_ends (S : Serves C r U b ε K K₀ Y) (k : ℕ) {m} (served : Served C U G b E.w u) (len : u.said.length + k + 1 = Sight.rounds Y b)
    (hm : ∀ j ∈ X.crew b, m j = message C U G b E.w u j) (h : Talking key b μ G K u w) :
    Ends r U N key E (fun _ w => Done b K w) (rounds b K K₀ k u.said.length u.last m) w := by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide S.fine.ok U.2 (b := b); omega)
  have sub : K₀ ⊆ (X.attempts b).toFinset := by rw [← S.chain j₀]; split_ifs; exacts [S.sub j₀, empty_subset _]
  induction k generalizing u m w
  all_goals
    let z : Y.Dg × Y.Coins := E.g (.inl (.step (u.said.length + 1) u.last (collect Y b u.said.length K₀ m)))
    let u' : Y.Sight := { u with last := z.1, said := u.said ++ [(collect Y b u.said.length K₀ m, z.2)] }
    have served' : Served C U G b E.w u' := by
      have := served.reply K₀ z.1 z.2 (by omega) sub
      rwa [← collect_congr hm] at this
    have len' : u'.said.length = u.said.length + 1 := by simp [u']
    have coins (j) : E.coins r (naming (K j) u) (collect Y b u.said.length (K j) m) = z := by
      rw [Fixed.coins, hashed_collect, S.chain, (same_naming _ _).length]; rfl
    have next (j) : E.next r (naming (K j) u) (collect Y b u.said.length (K j) m) = naming (K j) u' := by
      rw [Fixed.next, coins]; simp only [naming, u', List.map_append, List.map_cons, List.map_nil, naming_collect]
    have due (j) : (naming (K j) u).Takes b (collect Y b u.said.length (K j) m) := by
      rw [← (same_naming (K j) u).length]; exact takes_collect (by rw [(same_naming _ _).length]; omega) (S.sub j) m
    have stops (j) : E.Stops r (naming (K j) u) (collect Y b u.said.length (K j) m) ↔
        (∃ g, collect Y b u.said.length K₀ m = .level g) ∧ SeedEngine.Meets Y.node z.2.2 := by
      rw [Fixed.Stops, coins]; unfold collect; split_ifs <;> simp
    let A (j) (o : Option (Y.Sight × Phase) × (Y.Dg → Option (Y.tallying C).commits.Seat) × Firm.Stage) : Prop :=
      o = (some (naming (K j) u, .talking), fun _ => none, .ready)
    obtain ⟨⟨s, T, br⟩, τ⟩ := w
    simp only [rounds, round, LawfulMonad.bind_assoc, pure_bind]
    refine ends_seq (on_ask (z := .inl (.step (u.said.length + 1) u.last (collect Y b u.said.length K₀ m))) nofun ?_)
  case zero =>
    have go : ¬ ((∃ g, collect Y b u.said.length K₀ m = .level g) ∧ SeedEngine.Meets Y.node z.2.2) := by
      rintro ⟨⟨g, e⟩, -⟩
      unfold collect at e; unfold Sight.rounds at len
      cases hl : Y.blocks b <;> simp only [hl, Option.elim, Option.getD, List.length_nil] at e len <;> split_ifs at e <;> omega
    refine ends_then (sweep (I := fun _ w => Kept key b μ G w ∧ Passed b K ∅ w) (A := A) (B := fun j x o => ∃ salt,
      x.bind Sum.getRight? = some (E.hash (.commit u'.last j (entered C U G b E.t u' j) salt)) ∧ o = (some (naming (K j) u', .committed), update (fun _ => none) u'.last
        (some ⟨⟨X.crew b, univ, u'.name⟩, entered C U G b E.t u' j, salt, none, False, False, False⟩), .ready)) ?_ h.1 h.2)
      fun x w h => (tally_ends S served' (by omega) h.1.1 h.1.2 h.2).mono fun _ _ => .inl
    rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
    refine on_last (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) (due j) (mt (stops j).1 go) (by rw [(same_naming _ _).length]; omega) S.tally
      (mem_sdiff.2 ⟨hj, S.free j hj⟩) (congrFun (congrArg (·.2.1) o) _) fun salt => ?_
    dsimp only
    rw [next, k.ground, (same_naming (K j) u').entered rfl rfl]
    refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, n.first, n.done, n.broken⟩, ⟨salt, rfl, Prod.ext (by simp [own, Track.put]) (Prod.ext (funext fun κ => ?_)
      (congrArg (·.2.2) o))⟩, fun l hl => (own_seat hl).trans (own_put hl)⟩
    by_cases c : κ = u'.last
    · subst c; simp [own, Committing.State.put, naming]
    · simpa [own, Committing.State.put, naming, c] using congrArg (·.2.1 κ) o
  case succ k ih =>
    by_cases stop : (∃ g, collect Y b u.said.length K₀ m = .level g) ∧ SeedEngine.Meets Y.node z.2.2
    · refine ends_then (sweep (I := fun _ w => Kept key b μ G w ∧ Passed b K ∅ w) (A := A) (B := fun j x o => x = none ∧ o.1 = some (naming (K j) u', .over)) ?_ h.1 h.2)
        fun x w h => ?_
      · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
        refine on_stop (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) (due j) ((stops j).2 stop) ?_
        rw [next]
        exact ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, n.first, n.done, n.broken⟩, ⟨rfl, by simp [own, Track.put]⟩, fun l hl => own_put hl⟩
      · rw [if_neg fun c => c j₀ h₀ (h.2 j₀ h₀).1]
        obtain ⟨⟨g, e⟩, met⟩ := stop
        refine ends_pure (.inr ⟨fun c => by simp [Sight.rounds, c] at len, ⟨j₀, _, (h.2 j₀ h₀).2, (.level g, z.2), ?_, ⟨g, rfl⟩, met⟩, by simpa using h.1.2.broken⟩)
        simp [naming, u', e, Reply.naming]
    · refine ends_then (sweep (I := fun _ w => Kept key b μ G w ∧ Passed b K ∅ w) (A := A) (B := fun j x o => x = some (.inl (message C U G b E.w u' j)) ∧
        o = (some (naming (K j) u', .talking), fun _ => none, .ready)) ?_ h.1 h.2) fun x w h => ?_
      · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
        refine on_reply (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) (due j) (mt (stops j).1 stop) (by rw [(same_naming _ _).length]; omega) ?_
        rw [next, k.ground, (same_naming (K j) u').message rfl]
        exact ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, n.first, n.done, n.broken⟩, ⟨rfl, Prod.ext (by simp [own, Track.put]) (congrArg (·.2) o)⟩,
          fun l hl => own_put hl⟩
      · rw [if_pos fun j hj => by rw [(h.2 j hj).1]; nofun]
        have := ih (m := fun j => ((x j).bind Sum.getLeft?).getD (m j)) served' (by omega) (fun j hj => by rw [(h.2 j hj).1]; rfl) ⟨h.1, fun j hj => (h.2 j hj).2⟩
        rwa [len'] at this
/-- **The ends of the script.** All preparers have passed the tally, or all have stopped at a coin that meets a node. -/
theorem play_ends (S : Serves C r U b ε K K₀ Y) (hk : KeyTest key.2) : Ends r U N key E (fun _ w => Done b K w) (play b K K₀) (World.first Y C) := by
  refine ends_then (prepare_ends S.fine.ok hk b) ?_
  rintro _ ⟨⟨s, T, br⟩, τ⟩ ⟨μ, h⟩
  obtain rfl : T = _ := h.track
  have kept : Kept key b μ (groundOf key s (blankKnown Y) (blankOffer Y, μ)) ((s, _, br), τ) :=
    @id (Kept key b μ _ ((s, { known := some (blankKnown Y), offers := update (fun _ => none) b (some (blankOffer Y, μ)) }, br), τ))
    ⟨rfl, by simp, rfl, by simp, h.true⟩
  generalize groundOf key s (blankKnown Y) (blankOffer Y, μ) = G at kept
  refine ends_seq (on_ask (z := .inl (.name (b, []))) (fun _ _ e => by cases e; simp) ?_)
  refine ends_then (sweep (I := fun _ w => Kept key b μ G w ∧ Passed b K ∅ w) (A := fun j o => o = (none, fun _ => none, .ready))
    (B := fun j x o => x = some (message C U G b E.w (E.opening b []) j) ∧ o = (some (naming (K j) (E.opening b []), .talking), fun _ => none, .ready)) ?_
    ⟨kept, by simp [show s.1.chosen = _ from h.chosen], by simp, by simpa using h.whole⟩ fun j hj => ?_) fun m w h => ?_
  · rintro D ⟨⟨s, T, br⟩, τ⟩ j hj - ⟨k, n⟩ o
    refine on_start (k.stands (congrArg (·.2.2) o)) ⟨congrArg (·.1) o, k.string⟩ ?_
    rw [if_pos S.word, k.ground]
    exact ⟨⟨⟨k.known, k.offers, k.ground, by simp, k.true⟩, n.first, n.done, n.broken⟩, ⟨rfl, Prod.ext (by simp [own, Track.put, naming, Fixed.opening]) (congrArg (·.2) o)⟩,
      fun l hl => by simp [own, Track.put, hl]⟩
  · exact Prod.ext rfl (Prod.ext (by simp only [own, show τ = _ from h.tallies]; rfl) (h.ready j (mem_sdiff.2 ⟨hj, S.free j hj⟩)))
  · exact rounds_ends (u := E.opening b []) S _ (.start _ _) (by have : 0 < Sight.rounds Y b := by rw [Sight.rounds]; cases Y.blocks b <;> simp
                                                                 simp only [Fixed.opening, List.length_nil]; omega)
      (fun j hj => by rw [(h.2 j hj).1]; rfl) ⟨h.1, fun j hj => (h.2 j hj).2⟩

end RobustTables.Witness.Run
