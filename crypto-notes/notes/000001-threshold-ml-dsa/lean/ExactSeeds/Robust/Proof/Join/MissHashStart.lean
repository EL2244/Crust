import ExactSeeds.Robust.Proof.Join.MissHashSteps
/-! # A start -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open SeedEngine.Setting (Call User Adv Both Hash known user)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Miss (mem_law_pure mem_law_map mem_law_bind)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
open SeedEngine.Setting (put)

/-- The outcomes of a start. -/
theorem mem_user_start {ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop} {s : J.E.Func} {T : J.Table}
    {o : J.E.Dg → Option (J.Offer h)} {i : J.E.H} {x : J.E.Name} {p : J.E.Priv}
    {u : (Option (J.E.Dg × ℕ) × J.E.Func) × J.Table × (J.E.Dg → Option (J.Offer h))}
    (hu : u ∈ (law ((user J.X (.start i x p) s).serve (answers (truth J h) ends) (T, o))).support) :
    u = ((none, s), T, o) ∨ ∃ q rid, J.X.parse x = some q ∧ i ∈ q.prog.targets ∧ s.salt i ≠ none ∧
      Answered ends (.name x) T o rid u.2.1 u.2.2 ∧ u.1.2.known = s.known ∧ u.1.2.salt = update s.salt i none ∧
      ((u.1.1 = none ∧ u.1.2.records = s.records ∧ u.1.2.stand = s.stand) ∨ ∃ B : J.E.Record, u.1.1 = some (rid, s.count i) ∧
        B.x = x ∧ B.priv i = none ∧
        (s.records rid = some B ∨ (s.records rid = none ∧ B.req = q ∧ B.named = 0 ∧ B.stage = 0 ∧ B.first = none)) ∧
        u.1.2.records = update s.records rid (some { B with priv := update B.priv i (some p) }) ∧
        u.1.2.stand = put s.stand i (s.count i) (.joined rid)) := by
  simp only [user] at hu
  split at hu
  · exact .inl (mem_law_pure.1 hu)
  rename_i q hq
  split at hu
  swap
  · exact .inl (mem_law_pure.1 hu)
  rename_i fits
  simp only [serve_seq, serve_call, serve_pure] at hu
  obtain ⟨⟨rid, T', o'⟩, hv, hu⟩ := mem_law_bind.1 hu
  replace hu := mem_law_pure.1 hu
  have salted : s.salt i ≠ none := by rw [fits.2.1]; simp
  split at hu
  · rename_i k
    subst hu
    refine .inr ⟨q, rid, hq, fits.1, salted, mem_answers hv, rfl, rfl, .inr ⟨_, rfl, k.1, k.2, ?_, rfl, rfl⟩⟩
    dsimp only
    cases s.records rid with
    | none => exact .inr ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some B => exact .inl rfl
  · subst hu
    exact .inr ⟨q, rid, hq, fits.1, salted, mem_answers hv, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

theorem put_self {β : Type} (s : J.E.H → ℕ → β) (i : J.E.H) (n : ℕ) (b : β) : put s i n b i n = b := by simp [put]
theorem put_of_ne {β : Type} (s : J.E.H → ℕ → β) {i i' : J.E.H} {n n' : ℕ} (b : β) (ne : (i', n') ≠ (i, n)) :
    put s i n b i' n' = s i' n' := by
  by_cases hi : i' = i
  · subst hi
    have : n' ≠ n := fun e => ne (e ▸ rfl)
    simp [put, update_of_ne this]
  · simp [put, update_of_ne hi]

/-- A party joins the record `B` under the name `rid`. -/
theorem recordStep {l₀ l l' : Low J h} (F : Fine l₀ l) {i : J.E.H} {n : ℕ} {rid : J.E.Dg} {B : J.E.Record} {p : J.E.Priv}
    (hp : l'.pages = l.pages) (hT : l'.T = l.T) (ho : l'.desk.offers = l.desk.offers) (hw : l'.desk.went = l.desk.went)
    (hv : l'.desk.state.2 = l.desk.state.2) (hk : l'.s.known = l.s.known)
    (hr : l'.s.records = update l.s.records rid (some { B with priv := update B.priv i (some p) }))
    (hs : l'.s.stand = put l.s.stand i n (.joined rid)) (salt : ∀ i, l'.s.salt i ≠ none → l.s.known ≠ none ∧ i ∉ J.E.corrupt)
    (old : l.s.records rid = some B ∨ (l.s.records rid = none ∧ B.first = none))
    (named : l.T (.name B.x) = some rid ∧ J.X.parse B.x = some B.req ∧ B.named = 0 ∧ B.stage = 0 ∧ l.s.known ≠ none)
    (hg : l'.φ.guessed = l.φ.guessed) (ht : l'.φ.tested = l.φ.tested) (hm : ¬ l'.φ.missed) :
    Fine l₀ l' ∧ Grows l l' ∧ ∀ rid' ms g, Unoffered l' rid' ms g → Unoffered l rid' ms g := by
  have more (j) (e : (B.priv j).isSome) : (update B.priv i (some p) j).isSome := by
    by_cases k : j = i
    · subst k; simp
    · rwa [update_of_ne k]
  have keep (rid' B') (e : l.s.records rid' = some B') : ∃ B'', l'.s.records rid' = some B'' ∧ B''.req = B'.req ∧
      B''.spoiled = B'.spoiled ∧ ∀ j, (B'.priv j).isSome → (B''.priv j).isSome := by
    by_cases k : rid' = rid
    · subst k
      obtain rfl : B = B' := by
        rcases old with o | ⟨o, -⟩ <;> rw [o] at e <;> cases e
        rfl
      exact ⟨{ B with priv := update B.priv i (some p) }, by rw [hr, update_self], rfl, rfl, more⟩
    · exact ⟨B', by rw [hr, update_of_ne k, e], rfl, rfl, fun _ x => x⟩
  have joined (rid' B') (e : l.s.records rid' = some B') (k : B'.Joined) :
      ∃ B'', l'.s.records rid' = some B'' ∧ B''.Joined ∧ B''.req = B'.req := by
    obtain ⟨B'', e', r, -, pr⟩ := keep rid' B' e
    exact ⟨B'', e', fun j hj hc => pr j (k j (r ▸ hj) hc), r⟩
  have grows : Grows l l' := ⟨fun _ _ e => hT ▸ e, fun rid' B' e => let ⟨B'', a, b, _, c⟩ := keep rid' B' e; ⟨B'', a, b, c⟩,
    fun _ e => hk ▸ e, fun _ y e => ⟨y, hp ▸ e, rfl, rfl, rfl⟩, hg, ht⟩
  have ok : LowOk l' := by
    refine ⟨hT ▸ F.ok.inj, fun rid' B' e => ?_, by rw [hk]; exact salt, fun i' n' rid' r e => ?_, fun rid' B' e ne => ?_,
      fun rid' y e => ?_, by rw [hv, hw]; exact F.ok.went, fun rid' e => ?_, hm⟩
    · rw [hT, hk]; rw [hr] at e
      by_cases k : rid' = rid
      · subst k; rw [update_self] at e; cases e; exact named
      · rw [update_of_ne k] at e; exact F.ok.named rid' B' e
    · rw [hs] at e
      by_cases k : (i', n') = (i, n)
      · cases k; rw [put_self] at e; cases e
      · rw [put_of_ne _ _ k] at e
        obtain ⟨B', e', j⟩ := F.ok.going _ _ _ _ e
        obtain ⟨B'', a, b, -⟩ := joined _ _ e' j
        exact ⟨B'', a, b⟩
    · rw [hv]; rw [hr] at e
      by_cases k : rid' = rid
      · subst k; rw [update_self] at e; cases e
        exact old.elim (fun o => F.ok.first _ B o ne) fun o => absurd o.2 ne
      · rw [update_of_ne k] at e; exact F.ok.first rid' B' e ne
    · rw [hp] at e
      obtain ⟨B', e', j, r, j'⟩ := F.ok.page _ _ e
      obtain ⟨B'', a, b, c⟩ := joined _ _ e' j
      exact ⟨B'', a, b, r.trans c.symm, j'⟩
    · rw [hv] at e; rw [hp, hw]
      refine (F.ok.gone rid' e).imp_left fun ⟨B', e', sp⟩ => ?_
      obtain ⟨B'', a, -, b, -⟩ := keep _ _ e'
      exact ⟨B'', a, b ▸ sp⟩
  refine ⟨F.next ok grows, grows, fun rid' ms g ⟨y, hy, w, len, ne⟩ => ?_⟩
  rw [hp] at hy
  obtain ⟨k, e⟩ := F.ok.known_of_page hy
  exact ⟨y, hy, hT ▸ w, len, by rwa [ho, offerOf_congr e (hk.trans e) rid' rfl rfl rfl] at ne⟩

theorem startStep : StartStep J h := by
  intro l₀ want i x p l F r hr
  obtain ⟨y, hy, rfl⟩ := mem_mid_user hr
  obtain ⟨⟨⟨a, s'⟩, T', o'⟩, hu, rfl⟩ := mem_base_user hy
  refine or_iff_not_imp_left.2 fun k => ?_
  rcases mem_user_start hu with e | ⟨q, rid, hq, target, salted, ha, hk, hsalt, rest⟩
  · cases e
    exact stateStep F rfl rfl rfl rfl rfl rfl rfl rfl F.ok.salt rfl rfl (low_hit F.ok.hit fun _ _ _ p => p)
  dsimp only at ha hk hsalt rest k ⊢
  have salt (j) (hj : s'.salt j ≠ none) : l.s.known ≠ none ∧ j ∉ J.E.corrupt := by
    rw [hsalt] at hj
    by_cases hij : j = i
    · subst hij; simp at hj
    · exact F.ok.salt j (by rwa [update_of_ne hij] at hj)
  obtain ⟨F₁, S₁, last⟩ := tableStep (l' := ⟨l.pages, ⟨l.desk.state, T', o', l.desk.went⟩, l.φ⟩) F rfl rfl rfl ha
    (low_new k ha.last) rfl rfl F.ok.hit
  rcases rest with ⟨rfl, hr, hs⟩ | ⟨B, rfl, rfl, free, old, hr, hs⟩
  · obtain ⟨F₂, S₂⟩ := stateStep (l' := ⟨l.pages, ⟨(s', l.desk.state.2), T', o', l.desk.went⟩,
      l.φ.low want (.inl (.start i x p)) l.desk none ⟨(s', l.desk.state.2), T', o', l.desk.went⟩⟩) F₁ rfl rfl rfl rfl rfl hr hk hs
      salt rfl rfl (low_hit F.ok.hit fun _ _ _ p => hs ▸ p)
    exact ⟨F₂, S₁.trans S₂⟩
  have req : B.req = q := old.elim (fun o => Option.some.inj ((F.ok.named _ B o).2.1.symm.trans hq)) fun o => o.2.1
  have hit := low_hit (want := want) (c := .inl (.start i B.x p)) (a := some (rid, l.s.count i)) (d := l.desk)
    (d' := ⟨(s', l.desk.state.2), T', o', l.desk.went⟩) F.ok.hit fun i' n' out e => by
      dsimp only at e
      rw [hs] at e
      by_cases k : (i', n') = (i, l.s.count i)
      · cases k; rw [put_self] at e; cases e
      · rwa [put_of_ne _ _ k] at e
  obtain ⟨F₂, G₂, U₂⟩ := recordStep (l' := ⟨l.pages, ⟨(s', l.desk.state.2), T', o', l.desk.went⟩,
    l.φ.low want (.inl (.start i B.x p)) l.desk (some (rid, l.s.count i)) ⟨(s', l.desk.state.2), T', o', l.desk.went⟩⟩) F₁
    rfl rfl rfl rfl rfl hk hr hs salt (old.imp_right fun o => ⟨o.1, o.2.2.2.2⟩)
    ⟨last, req ▸ hq, old.elim (fun o => (F.ok.named _ B o).2.2.1) fun o => o.2.2.1,
      old.elim (fun o => (F.ok.named _ B o).2.2.2.1) fun o => o.2.2.2.1, (F.ok.salt i salted).1⟩ rfl rfl hit
  refine ⟨F₂, S₁.toGrows.trans G₂, rfl, (F.ok.salt i salted).2, fun rid' ms g u => ?_, fun rid' ne => ?_, fun i' n' ne => ?_, ?_,
    fun B' e => ?_, { B with priv := update B.priv i (some p) }, ?_, req ▸ hq, by simp, req ▸ target⟩
  · obtain ⟨y, hy, w, len, ne⟩ := U₂ rid' ms g u
    have new := low_new k ha.last
    rcases ha with ⟨-, rfl, rfl⟩ | ⟨e₀, rfl, off, -⟩
    · exact ⟨y, hy, w, len, ne⟩
    have w' := (leads_update (fun g o => ⟨by simp [fieldOf], fun z' v t f =>
      new e₀ g o (.inl (.inl ⟨z', v, t, .inr f⟩))⟩) w).resolve_right (by simp)
    obtain ⟨B', hB', -⟩ := F.ok.page _ _ hy
    obtain ⟨z', v, t, o'⟩ := leads_out F.ok hB' w'
    exact ⟨y, hy, w', len, fun e => ne ((off g fun o => new e₀ g o (.inl (.inl ⟨z', v, t, .inl o'⟩))).trans e)⟩
  · exact (congrFun hr rid').trans (update_of_ne ne ..)
  · exact (congrFun (congrFun hs i') n').trans (put_of_ne _ _ ne)
  · exact (congrFun (congrFun hs i) _).trans (put_self ..)
  · rcases old with o | ⟨o, -⟩ <;> rw [o] at e <;> cases e
    exact free
  · exact (congrFun hr rid).trans (update_self ..)
end ExactSeeds.Robust.Join.Proof.Miss
