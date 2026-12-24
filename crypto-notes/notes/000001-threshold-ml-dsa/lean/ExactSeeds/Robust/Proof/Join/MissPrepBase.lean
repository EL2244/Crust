import ExactSeeds.Robust.Proof.Join.MissPrepTools
/-! # Single calls of the preparation -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open SeedEngine.Setting (Call User Adv Both Hash known user put)
open LowerBounds.Exact (law)
open SlotBatch.Prep (preparing)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ : Low J h} {want : Option J.E.Dg}

variable (l₀ want) in
/-- A call of the adversary of the preparation. -/
def bot (y : SlotBatch.Prep.Ask J.E (J.ρ h)) (x : Pair J h) : PMF (y.Ans × Pair J h) := bottom l₀ want (.inr y) x

theorem mem_bot {y : SlotBatch.Prep.Ask J.E (J.ρ h)} {x : Pair J h} {r} (m : r ∈ (bot l₀ want y x).support) :
    ∃ u ∈ (law (base (truth J h) (Ends l₀.s l₀.pages) want (.inr y) x.1)).support,
      r = (u.1, u.2, x.2.low want (.inr y) x.1 u.1 u.2) := by
  unfold bot bottom marked at m
  rw [LowerBounds.Exact.law_map, PMF.mem_support_map_iff] at m
  obtain ⟨u, hu, e⟩ := m
  exact ⟨u, hu, e.symm⟩

/-- A step that changes the state of the functionality alone. -/
theorem step_state {x : Pair J h} (ok : DeskOk x.1) {c} {a} {s' : J.E.Func}
    (recs : ∀ r B, x.1.state.1.records r = some B → ∃ B', s'.records r = some B' ∧ B'.x = B.x ∧ B'.req = B.req ∧
      B'.named = B.named ∧ B'.stage = B.stage ∧ B'.priv = B.priv ∧ (B.spoiled → B'.spoiled) ∧
      (B'.first ≠ none → B.first ≠ none ∨ x.1.state.2 r ≠ none))
    (same : ∀ r, x.1.state.1.records r = none → s'.records r = none)
    (known : ∀ k, x.1.state.1.known = some k → s'.known = some k) (salt : s'.salt = x.1.state.1.salt)
    (joined : ∀ i n r, s'.stand i n = .joined r → x.1.state.1.stand i n = .joined r)
    (stays : ∀ i n r k, s'.stand i n = .going r k → (∃ k', x.1.state.1.stand i n = .going r k') ∨
      x.1.state.1.stand i n = .joined r ∧ ∃ B, x.1.state.1.records r = some B ∧ B.Joined)
    (pass : ∀ i n r k out, x.1.state.1.stand i n = .going r k → s'.stand i n = .passed out → x.1.went r = some out.digest) :
    let d' : J.Desk h := { x.1 with state := (s', x.1.state.2) }
    Step none x (d', x.2.low want c x.1 a d') where
  ok := ⟨fun i n r k e => by
      obtain ⟨B, b, j⟩ : ∃ B, x.1.state.1.records r = some B ∧ B.Joined :=
        (stays i n r k e).elim (fun ⟨k', e'⟩ => ok.going i n r k' e') (·.2)
      obtain ⟨B', b', -, b2, -, -, b5, -⟩ := recs r B b
      exact ⟨B', b', joined_congr b2 (fun _ s => b5 ▸ s) j⟩,
    fun r B' e' f => by
      cases e : x.1.state.1.records r with
      | none => exact absurd ((same r e).symm.trans e') (by simp)
      | some B =>
        obtain ⟨B'', e'', -, -, -, -, -, -, t⟩ := recs r B e
        cases e'.symm.trans e''
        exact (t f).elim (ok.first r B e) id, ok.went⟩
  table := rfl
  offers _ _ _ := rfl
  recs r B e := by
    obtain ⟨B', e', b1, b2, b3, b4, b5, b6, -⟩ := recs r B e
    exact ⟨B', e', b1, b2, b3, b4, b5, b6⟩
  same := same
  known := known
  salt := salt
  joined := joined
  stays i n r k e := (stays i n r k e).symm.imp (·.1) id
  clash := .inl
  guessed := rfl
  tested := rfl
  missed m := m.elim id fun ⟨i, n, r, k, out, e, e', w⟩ => absurd (pass i n r k out e e') w
  kept _ e := ⟨e, rfl⟩
  others _ _ e := e

theorem recs_refl {s : J.E.Func} {v : J.E.Dg → Prop} : ∀ r B, s.records r = some B → ∃ B', s.records r = some B' ∧ B'.x = B.x ∧
    B'.req = B.req ∧ B'.named = B.named ∧ B'.stage = B.stage ∧ B'.priv = B.priv ∧ (B.spoiled → B'.spoiled) ∧
    (B'.first ≠ none → B.first ≠ none ∨ v r) := fun _ B e => ⟨B, e, rfl, rfl, rfl, rfl, rfl, id, .inl⟩
theorem put_cases {β : Type} {s : J.E.H → ℕ → β} {i i' : J.E.H} {n n' : ℕ} {b c : β} (e : put s i n b i' n' = c) :
    (i' = i ∧ n' = n ∧ b = c) ∨ s i' n' = c := by
  unfold put at e
  by_cases hi : i' = i
  · subst hi
    by_cases hn : n' = n
    · subst hn; simp only [update_self] at e; exact .inl ⟨rfl, rfl, e⟩
    · simp only [update_self, update_of_ne hn] at e; exact .inr e
  · rw [update_of_ne hi] at e; exact .inr e
theorem note_self (s : J.E.Func) (r : J.E.Dg) (B : J.E.Record) : (s.note r B).records r = some B := by
  simp [SeedEngine.Setting.Func.note]
theorem note_other (s : J.E.Func) {r r' : J.E.Dg} (n : r' ≠ r) (B : J.E.Record) : (s.note r B).records r' = s.records r' :=
  update_of_ne n ..
/-- A step that changes nothing but marks. -/
theorem step_same {x : Pair J h} (ok : DeskOk x.1) {c} {a} : Step none x (x.1, x.2.low want c x.1 a x.1) :=
  step_state (s' := x.1.state.1) ok recs_refl (fun _ e => e) (fun _ e => e) rfl (fun _ _ _ e => e) (fun _ _ _ k e => .inl ⟨k, e⟩)
    fun _ _ _ _ _ e e' => by rw [e] at e'; cases e'
/-- A step that sets the state of one run. -/
theorem step_stand {x : Pair J h} (ok : DeskOk x.1) {c} {a} {s' : J.E.Func} {i n b} (r : s'.records = x.1.state.1.records)
    (k : s'.known = x.1.state.1.known) (t : s'.salt = x.1.state.1.salt) (e : s'.stand = put x.1.state.1.stand i n b)
    (j : ∀ r, b ≠ .joined r) (p : ∀ o, b ≠ .passed o)
    (g : ∀ r k, b = .going r k → (∃ k', x.1.state.1.stand i n = .going r k') ∨
      x.1.state.1.stand i n = .joined r ∧ ∃ B, x.1.state.1.records r = some B ∧ B.Joined) :
    let d' : J.Desk h := { x.1 with state := (s', x.1.state.2) }
    Step none x (d', x.2.low want c x.1 a d') :=
  step_state ok (by rw [r]; exact recs_refl) (by rewrite [r]; exact fun _ e => e) (by rewrite [k]; exact fun _ e => e) t
    (fun _ _ r e' => (put_cases (e ▸ e')).elim (fun y => absurd y.2.2 (j r)) id)
    (fun _ _ r k e' => (put_cases (e ▸ e')).elim (fun ⟨a, b, c⟩ => a ▸ b ▸ g r k c) fun y => .inl ⟨k, y⟩)
    fun _ _ _ _ o e₀ e' => (put_cases (e ▸ e')).elim (fun y => absurd y.2.2 (p o)) fun y => by rw [e₀] at y; cases y

/-- A call that the preparation answers with no draw. -/
theorem bot_pure {y : SlotBatch.Prep.Ask J.E (J.ρ h)} {x : Pair J h} {a} {d'}
    (e : base (truth J h) (Ends l₀.s l₀.pages) want (.inr y) x.1 = pure (a, d')) {r} (m : r ∈ (bot l₀ want y x).support) :
    r = (a, d', x.2.low want (.inr y) x.1 a d') := by
  obtain ⟨u, hu, rfl⟩ := mem_bot m
  rw [e, LowerBounds.Exact.law_pure, PMF.mem_support_pure_iff] at hu
  rw [hu]

variable {x : Pair J h} (ok : DeskOk x.1)
include ok
theorem bot_look {r} (m : r ∈ (bot l₀ want .look x).support) : r.1 = SlotBatch.Prep.bare x.1.state.1 ∧ r.2.1 = x.1 ∧ Step none x r.2 := by
  rw [bot_pure (a := SlotBatch.Prep.bare x.1.state.1) (d' := x.1) rfl m]
  exact ⟨rfl, rfl, step_same ok⟩
theorem bot_points {r} (m : r ∈ (bot l₀ want .points x).support) : Step none x r.2 := by
  rw [bot_pure (d' := x.1) rfl m]
  exact step_same ok
theorem bot_fix {k r} (m : r ∈ (bot l₀ want (.fix k) x).support) : Step none x r.2 := by
  rw [bot_pure rfl m]
  exact step_state (s' := { x.1.state.1 with known := some (x.1.state.1.known.getD k) }) ok recs_refl (fun _ e => e)
    (fun _ e => by simp [e]) rfl (fun _ _ _ e => e) (fun _ _ _ k e => .inl ⟨k, e⟩) fun _ _ _ _ _ e e' => by
      have e' : x.1.state.1.stand _ _ = _ := e'
      rw [e] at e'; cases e'
theorem bot_go {i n r} (m : r ∈ (bot l₀ want (.go i n) x).support) : Step none x r.2 := by
  rw [bot_pure rfl m]
  dsimp only
  split
  · rename_i rid e
    split
    · rename_i B b
      split_ifs with j
      · exact step_stand ok rfl rfl rfl rfl (by simp) (by simp) fun r k c => by cases c; exact .inr ⟨e, B, b, j⟩
      · exact step_same ok
    · exact step_same ok
  · exact step_same ok
theorem bot_take {i n r} (m : r ∈ (bot l₀ want (.take i n) x).support) : Step none x r.2 := by
  rw [bot_pure rfl m]
  dsimp only
  split
  · rename_i rid k e
    exact step_stand ok rfl rfl rfl rfl (by simp) (by simp) fun r k c => by cases c; exact .inl ⟨_, e⟩
  · exact step_same ok
theorem bot_judge {i n o r} (m : r ∈ (bot l₀ want (.judge i n o) x).support)
    (pre : ∀ g e y rid k, o = some (g, e, y) → x.1.state.1.stand i n = .going rid k → Under x.1 rid (some g)) :
    Step none x r.2 := by
  rw [bot_pure rfl m]
  have fail {c a} := step_stand (want := want) (c := c) (a := a) (s' := { x.1.state.1 with stand := put x.1.state.1.stand i n .over })
    ok rfl rfl rfl rfl (by simp) (by simp) (by simp)
  dsimp only
  split
  · rename_i rid k g e y st
    split
    · rename_i B held gives b v
      split_ifs with c
      · have w : x.1.went rid = some g := by
          rcases pre g e y rid k rfl st (by simp [v]) with ⟨B', b', s⟩ | ⟨g', e', w⟩
          · cases b.symm.trans b'; exact absurd s c.1
          · cases e'; exact w
        refine step_state ok (fun r B' b' => ?_) (fun r e' => ?_) (fun _ e => e) rfl
          (fun _ _ r e' => (put_cases e').elim (fun y => by cases y.2.2) id)
          (fun _ _ r k e' => (put_cases e').elim (fun y => by cases y.2.2) fun y => .inl ⟨k, y⟩)
          fun i' n' r k' out e₀ e' => (put_cases e').elim (fun ⟨a, b, c⟩ => ?_) fun y => by
            have y : x.1.state.1.stand _ _ = _ := y
            rw [e₀] at y; cases y
        · by_cases hr : r = rid
          · subst hr
            cases b.symm.trans b'
            exact ⟨_, note_self x.1.state.1 r _, rfl, rfl, rfl, rfl, rfl, id, fun _ => .inr (by simp [v])⟩
          · exact ⟨B', (note_other x.1.state.1 hr _).trans b', rfl, rfl, rfl, rfl, rfl, id, .inl⟩
        · have hr : r ≠ rid := fun t => by rw [t, b] at e'; cases e'
          exact (note_other x.1.state.1 hr _).trans e'
        · subst a b
          cases st.symm.trans e₀
          cases c; exact w
      · exact fail
    · exact fail
  · exact fail
  · exact fail
  · exact step_same ok
theorem bot_draw {rid z named gives r} (m : r ∈ (bot l₀ want (.draw rid z named gives) x).support) :
    Step (some rid) x r.2 ∧ r.2.1.state.1 = x.1.state.1 ∧ ∀ g, want = some g → x.1.offers g = some ⟨rid, z, named⟩ →
      x.1.state.2 rid = none → r.2.1.state.2 rid ≠ none → r.2.1.went rid = some g := by
  obtain ⟨u, hu, rfl⟩ := mem_bot m
  have still : u = ((), x.1) → Step (some rid) x (u.2, x.2.low want (.inr (.draw rid z named gives)) x.1 u.1 u.2) ∧
      u.2.state.1 = x.1.state.1 ∧ ∀ g, want = some g → x.1.offers g = some ⟨rid, z, named⟩ →
      x.1.state.2 rid = none → u.2.state.2 rid ≠ none → u.2.went rid = some g := by
    rintro rfl
    exact ⟨(step_same ok).widen _, rfl, fun _ _ _ a b => absurd a b⟩
  unfold base at hu
  dsimp only at hu
  split at hu
  · rename_i B b
    split_ifs at hu with c
    · simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hu
      obtain ⟨g, hg, held, -, rfl⟩ := hu
      refine ⟨⟨⟨ok.going, fun r B' b' f => ?_, fun r v => ?_⟩, rfl, fun k g' o => ?_,
        fun _ B e => ⟨B, e, rfl, rfl, rfl, rfl, rfl, id⟩, fun _ e => e, fun _ e => e, rfl, fun _ _ _ e => e,
        fun _ _ _ k e => .inr ⟨k, e⟩, .inl, rfl, rfl, fun m => m.elim id fun ⟨_, _, _, _, _, e, e', _⟩ => ?_, fun r v => ?_,
        fun r n v => ?_⟩, rfl, fun g' w o _ _ => ?_⟩
      · by_cases n : r = rid
        · simp [n]
        · simpa [update_of_ne n] using ok.first r B' b' f
      · by_cases n : r = rid
        · simp [n] at v
        · simpa [update_of_ne n] using ok.went r (by simpa [update_of_ne n] using v)
      · by_cases n : g' = g
        · subst n
          by_contra t
          exact k (.inr (.inr (.inl ⟨rid, g', ok.went rid c.2.1, update_self rid (some g') x.1.went, fun y => t y.2.symm,
            .inl (o.imp fun _ => Exists.imp fun _ y => ⟨y.1, .inl y.2⟩)⟩)))
        · exact update_of_ne n ..
      · have e' : x.1.state.1.stand _ _ = _ := e'
        rw [e] at e'; cases e'
      · have n : r ≠ rid := fun t => v (t ▸ c.2.1)
        exact ⟨by simpa [update_of_ne n] using v, update_of_ne n ..⟩
      · have n : r ≠ rid := fun t => n (congrArg some t)
        simpa [update_of_ne n] using v
      · subst w
        simp only [Option.filter, o, decide_true, if_true, Option.elim, LowerBounds.Exact.law_pure, PMF.mem_support_pure_iff] at hg
        subst hg
        exact update_self rid (some g) x.1.went
    · exact still (by simpa using hu)
  · exact still (by simpa using hu)
theorem bot_spoil {rid r} (m : r ∈ (bot l₀ want (.spoil rid) x).support) :
    Step none x r.2 ∧ (∀ B, x.1.state.1.records rid = some B → B.first = none → x.1.state.2 rid ≠ none → Spoiled r.2.1 rid) ∧
      ∀ y, r.1 = some y → ∃ B, x.1.state.1.records rid = some B ∧ y.2.2 = B.priv := by
  cases b : x.1.state.1.records rid with
  | none =>
    rw [bot_pure (a := none) (d' := x.1) (by unfold base preparing; simp only [b]; rfl) m]
    exact ⟨step_same ok, by simp, by simp⟩
  | some B =>
    cases v : x.1.state.2 rid with
    | none =>
      rw [bot_pure (a := none) (d' := x.1) (by unfold base preparing; simp only [b, v]; rfl) m]
      exact ⟨step_same ok, by simp, by simp⟩
    | some y =>
      by_cases f : B.first = none
      · have e : base (truth J h) (Ends l₀.s l₀.pages) want (.inr (.spoil rid)) x.1 = pure ((y.1.spoils 0).map (·, B.car, B.priv),
            { x.1 with state := (x.1.state.1.note rid { B with spoiled := True }, x.1.state.2) }) := by
          have e1 : x.1.state.1.note rid { B with car := B.car } = x.1.state.1 := by
            unfold SeedEngine.Setting.Func.note; rw [← b, update_eq_self]
          have e2 : update x.1.state.2 rid (some (y.1, y.2)) = x.1.state.2 := by rw [Prod.mk.eta, ← v, update_eq_self]
          unfold base
          simp only [b, v]
          split_ifs
          · show (_ <$> Prog.serve _ (preparing _ _ _ _ _ _ (x.1.state.1.note rid { B with car := B.car },
              update x.1.state.2 rid (some (y.1, y.2)))) _) = _
            rw [e1, e2]; unfold preparing; simp only [b, v, f]; rfl
          · unfold preparing; simp only [b, v, f]; rfl
        rw [bot_pure e m]
        refine ⟨step_state ok (fun r B' b' => ?_) (fun r e' => ?_) (fun _ e => e) rfl (fun _ _ _ e => e)
          (fun _ _ _ k e => .inl ⟨k, e⟩) fun _ _ _ _ _ e e' => ?_, fun _ _ _ _ => ⟨_, note_self .., trivial⟩, fun z e => ?_⟩
        · by_cases hr : r = rid
          · subst hr
            cases b.symm.trans b'
            exact ⟨{ B with spoiled := True }, note_self x.1.state.1 _ _, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, .inl⟩
          · exact ⟨B', (note_other x.1.state.1 hr _).trans b', rfl, rfl, rfl, rfl, rfl, id, .inl⟩
        · have hr : r ≠ rid := fun t => by rw [t, b] at e'; cases e'
          exact (note_other x.1.state.1 hr _).trans e'
        · have e' : x.1.state.1.stand _ _ = _ := e'
          rw [e] at e'; cases e'
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
          exact ⟨B, rfl, rfl⟩
      · rw [bot_pure (a := none) (d' := x.1) (by unfold base preparing; simp only [b, v, f, false_and, if_false]; rfl) m]
        exact ⟨step_same ok, fun _ e t => absurd (Option.some.inj e ▸ t) f, by simp⟩
end ExactSeeds.Robust.Join.Proof.Miss
