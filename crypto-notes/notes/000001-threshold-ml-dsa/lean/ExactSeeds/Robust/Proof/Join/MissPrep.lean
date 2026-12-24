import ExactSeeds.Robust.Proof.Join.MissPrepBody
/-! # Calls of the adversary through the simulator of the preparation -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open SeedEngine.Setting (Call User Adv Both Hash known user put adversary)
open SlotBatch.Prep (Ask.Ans)
open SlotBatch.Joined.Proof.Miss (afterMend onPage body)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ : Low J h} {want : Option J.E.Dg}

theorem Step.under' {o : Option J.E.Dg} {x x' : Pair J h} (a : Step o x x') {r : J.E.Dg} {F : Option J.E.Dg}
    (v : x.1.state.2 r ≠ none) (u : Under x.1 r F) : Under x'.1 r F := fun _ => by
  rcases u v with s | ⟨g, e, w⟩
  exacts [.inl (a.spoiled s), .inr ⟨g, e, (a.kept r v).2.trans w⟩]

theorem mem_afterMend {c : J.E.Adv} (p : Plays c) {x : Pair J h} (ok : DeskOk x.1) {s : J.E.Func} {rid B} {book : J.Pages h}
    {y : SlotBatch.Prep.Page (J.link h)} (b : x.1.state.1.records rid = some B) (j : B.Joined) (q : y.R.req = B.req) (j' : y.R.Joined)
    (u : Under x.1 rid (y.R.first.map Prod.fst)) (ab : SlotBatch.Prep.about s c = some rid) (np : ∀ i n out, s.stand i n ≠ .passed out)
    (pre : ∀ i n g e got t, c = .judge i n (some (g, e, got, t)) → (∀ rid' k, x.1.state.1.stand i n = .going rid' k → rid' = rid) ∧
      want = some g ∧ x.1.offers g = some (offerOf s rid y y.R.named y.R.stage)) :
    ∀ r ∈ (lawWith (bot l₀ want) (afterMend (J.link h) J.π.reading J.D.A J.matching c book s rid y) x).support,
      Step (some rid) x r.2 ∧ ∃ y', r.1.2 = update book rid (some y') ∧ y'.o = y.o ∧ y'.ε = y.ε ∧ y'.R.req = y.R.req ∧
        y'.R.Joined ∧ Under r.2.1 rid (y'.R.first.map Prod.fst) ∧ (y'.R.named, y'.R.stage) = namedAfter c rid y.R := by
  intro r m
  unfold afterMend at m
  replace m := mem_lawWith_seq.1 m
  obtain ⟨⟨⟨a, s'⟩, x₁⟩, m₁, m⟩ := m
  obtain ⟨e₁, pl⟩ := mem_playOn p m₁
  obtain rfl : x₁ = x := e₁
  obtain ⟨R', e', ch⟩ := pl.records rid y.R (by simp [SlotBatch.Prep.mix])
  dsimp only at m e'
  rw [e', Option.getD_some] at m
  replace m := mem_lawWith_seq.1 m
  obtain ⟨r₂, m₂, m⟩ := m
  have u₁ : Under x₁.1 rid (R'.first.map Prod.fst) := fun v => (u v).imp id fun ⟨g, e, w⟩ => ⟨g, ch.first g e, w⟩
  have j₁ : R'.Joined := joined_congr ch.req (fun _ t => ch.priv ▸ t) j'
  obtain ⟨a₂, u₂⟩ := mem_handOn (o := some rid) (Q := fun x' => Under x'.1 rid (R'.first.map Prod.fst)) ok
    (fun _ a => a.under (by simp) u₁) (fun _ _ u a => a.under (by simp) u) (fun i n g e got t out hc st r₃ m₃ => by
      obtain ⟨link, w, o⟩ := pre i n g e got t hc
      obtain st' | ⟨rid', k, g', _, _, _, R'', st', e₁, e₂, f⟩ := pl.passed i n _ out hc st
      · exact absurd st' (np i n out)
      cases e₁
      have : rid' = rid := by
        have st' : s.stand i n = .going rid' k := st'
        subst hc
        simpa [SlotBatch.Prep.about, st'] using ab
      subst this
      cases e'.symm.trans e₂
      split_ifs at m₃
      · cases mem_lawWith_pure.1 m₃
        exact ⟨.refl ok _, u₁, fun r' k' t => link r' k' t ▸ f ▸ u₁⟩
      · unfold SlotBatch.Prep.draws at m₃
        rw [lawWith_call] at m₃
        obtain ⟨a₃, same, went⟩ := bot_draw ok m₃
        have u₃ : Under r₃.2.1 rid' (some g) := by
          by_cases v : x₁.1.state.2 rid' = none
          · refine fun v' => .inr ⟨g, rfl, went g w (o.trans ?_) v v'⟩
            have := ch.named
            subst hc
            obtain ⟨n1, n2⟩ := Prod.mk.inj this
            unfold offerOf SlotBatch.Prep.Page.note
            dsimp only
            rw [n1, n2, ch.req]
            rfl
          · exact a₃.under' v (f ▸ u₁)
        exact ⟨a₃, f ▸ u₃, fun r' k' t => link r' k' (same ▸ t) ▸ u₃⟩) r₂ m₂
  split_ifs at m
  · replace m := mem_lawWith_seq.1 m
    obtain ⟨r₃, m₃, m⟩ := m
    cases mem_lawWith_pure.1 m
    obtain ⟨B', b', -, b2, -, -, b5, -⟩ := a₂.recs rid B b
    obtain ⟨a₃, u₃, e1, e2, e3, e4, e5, e6, e7⟩ := mem_mends a₂.ok b' (joined_congr b2 (fun _ t => b5 ▸ t) j)
      (ch.req.trans (q.trans b2.symm)) j₁ u₂ r₃ m₃
    exact ⟨a₂.trans a₃, r₃.1, rfl, e1, e2, e3.trans ch.req, e4, e5 ▸ u₃, e6 ▸ e7 ▸ ch.named⟩
  · cases mem_lawWith_pure.1 m
    exact ⟨a₂, _, rfl, rfl, rfl, ch.req, j₁, u₂, ch.named⟩

/-- What a played call does to pages. -/
structure Paged (c : J.E.Adv) (l l' : Low J h) : Prop where
  other : ∀ rid, (∀ e, c ≠ .name rid e) → l'.seen rid = l.seen rid
  name : ∀ rid e B, c = .name rid e → l.s.records rid = some B → B.Joined → (l.seen rid).2 < B.req.prog.span →
    l'.seen rid = (fun p => if B.req.prog.round p = (l.seen rid).2 + 1 ∧ B.req.prog.target p = none then e p
      else (l.seen rid).1 p, (l.seen rid).2 + 1)
  shown : ∀ rid S B, c = .show rid S → l.s.records rid = some B → B.Joined → l'.pages rid ≠ none

theorem namedAfter_other {c : J.E.Adv} {rid : J.E.Dg} (n : ∀ e, c ≠ .name rid e) (R : J.E.Record) :
    namedAfter c rid R = (R.named, R.stage) := by
  unfold namedAfter
  split
  · exact if_neg fun t => n _ (by rw [t.1])
  · rfl

theorem mem_body {c : J.E.Adv} (p : Plays c) {l : Low J h} (fine : Fine l₀ l)
    (pre : ∀ i n g e got t, c = .judge i n (some (g, e, got, t)) → want = some g ∧ ∀ rid k, l.s.stand i n = .going rid k →
      ∃ y, l.pages rid = some y ∧ l.desk.offers g = some (offerOf l.s rid y y.R.named y.R.stage)) :
    ∀ r ∈ (lawWith (bot l₀ want) (body (J.link h) J.π.reading J.D.A J.matching c l.pages) (l.desk, l.φ)).support,
      After l₀ ⟨r.1.2, r.2.1, r.2.2⟩ (Moves l₀ l ⟨r.1.2, r.2.1, r.2.2⟩ ∧ Paged c l ⟨r.1.2, r.2.1, r.2.2⟩) := by
  intro r m
  unfold body at m
  replace m := mem_lawWith_seq.1 m
  obtain ⟨⟨s, x⟩, m₁, m⟩ := m
  rw [lawWith_call] at m₁
  obtain ⟨e₀, d, a₁⟩ := bot_look (x := (l.desk, l.φ)) fine.ok.desk m₁
  obtain ⟨d', φ⟩ := x
  obtain rfl : s = SlotBatch.Prep.bare l.s := e₀
  obtain rfl : d' = l.desk := d
  have np : ∀ i n out, (SlotBatch.Prep.bare l.s).stand i n ≠ .passed out := fun _ _ => bare_stand.1
  have there : ∀ rid B, SlotBatch.Prep.about (SlotBatch.Prep.bare l.s) c = some rid → l.s.records rid = some B → B.Joined →
      ((SlotBatch.Prep.about (SlotBatch.Prep.bare l.s) c).bind fun rid => ((SlotBatch.Prep.bare l.s).records rid).bind fun R =>
        if R.Joined then some (rid, R) else none) ≠ none := fun rid B ab b j => by
    cases e : (SlotBatch.Prep.bare l.s).records rid with
    | none => simp [SlotBatch.Prep.bare, b] at e
    | some R =>
      obtain ⟨B', b', -, -, -, -, t⟩ := bare_record e
      cases b.symm.trans b'
      simp [ab, e, t.2 j]
  dsimp only at m
  split at m
  · rename_i e
    replace m := mem_lawWith_seq.1 m
    obtain ⟨⟨⟨a, s'⟩, x₂⟩, m₂, m⟩ := m
    obtain ⟨e₁, pl⟩ := mem_playOn p m₂
    obtain rfl : x₂ = (l.desk, φ) := e₁
    replace m := mem_lawWith_seq.1 m
    obtain ⟨r₃, m₃, m⟩ := m
    cases mem_lawWith_pure.1 m
    obtain ⟨a₃, -⟩ := mem_handOn (o := none) (Q := fun _ => True) a₁.ok (fun _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun i n g e' got t out hc st => by
        obtain st' | ⟨rid, k, _, _, _, _, _, st', -⟩ := pl.passed i n _ out hc st
        · exact absurd st' (np i n out)
        · have st' : (SlotBatch.Prep.bare l.s).stand i n = .going rid k := st'
          obtain ⟨B, b, j⟩ := fine.ok.going i n rid k ((bare_stand.2 rid k).1 st')
          exact absurd e (there rid B (by subst hc; simp [SlotBatch.Prep.about, st']) b j)) r₃ m₃
    refine (assemble fine (a₁.trans a₃) (fun _ _ => rfl) (by simp)).imp id fun ⟨f, v⟩ => ⟨f, v, fun _ _ => rfl, ?_, ?_⟩
    · rintro rid _ B rfl b j; exact absurd e (there rid B rfl b j)
    · rintro rid _ B rfl b j; exact absurd e (there rid B rfl b j)
  · rename_i rid R e
    obtain ⟨rid', ab, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨R', e, e'⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e' with jR
    cases e'
    obtain ⟨B, b, q, n1, n2, n3, jj⟩ := bare_record e
    have j := jj.1 jR
    obtain ⟨-, -, z1, z2, kn⟩ := fine.ok.named rid B b
    obtain ⟨k, kn⟩ := Option.ne_none_iff_exists'.1 kn
    unfold onPage at m
    replace m := mem_lawWith_seq.1 m
    obtain ⟨⟨y, x₂⟩, m₂, m⟩ := m
    have hy : x₂ = (l.desk, φ) ∧ y.R.req = B.req ∧ y.R.Joined ∧ Under l.desk rid (y.R.first.map Prod.fst) ∧
        l.seen rid = (y.R.named, y.R.stage) ∧ ∀ y', l.pages rid = some y' → y = y' := by
      have u := fine.ok.under rid
      cases e : l.pages rid with
      | none =>
        rw [e] at m₂ u
        obtain ⟨o, rfl⟩ := mem_lawWith_sample.1 m₂
        have : y.R = R := opens_record o
        refine ⟨rfl, this ▸ q, this ▸ jR, fun v => (u v).imp id (by simp), ?_, by simp⟩
        simp [Low.seen, e, this, n1, n2, z1, z2]
      | some y' =>
        rw [e] at m₂ u
        cases mem_lawWith_pure.1 m₂
        obtain ⟨B', b', -, q', j'⟩ := fine.ok.page rid y e
        cases b.symm.trans b'
        exact ⟨rfl, q', j', u, by simp [Low.seen, e], fun _ t => Option.some.inj t⟩
    obtain ⟨rfl, q', j', u, sn, old⟩ := hy
    have key : Step (some rid) (l.desk, φ) r.2 ∧ ∃ y', r.1.2 = update l.pages rid (some y') ∧ y'.o = y.o ∧ y'.ε = y.ε ∧
        y'.R.req = y.R.req ∧ y'.R.Joined ∧ Under r.2.1 rid (y'.R.first.map Prod.fst) ∧
        (y'.R.named, y'.R.stage) = namedAfter c rid y.R := by
      dsimp only at m
      split_ifs at m with sp
      · replace m := mem_lawWith_seq.1 m
        obtain ⟨r₃, m₃, m⟩ := m
        obtain ⟨a₃, u₃, e1, e2, e3, e4, e5, e6, e7⟩ := mem_mends (x := (l.desk, φ)) a₁.ok b j q' j' u r₃ m₃
        obtain ⟨B', b', -, b2, -, -, b5, -⟩ := a₃.recs rid B b
        obtain ⟨a₄, y', t0, t1, t2, t3, t4, t5, t6⟩ := mem_afterMend p a₃.ok b' (joined_congr b2 (fun _ t => b5 ▸ t) j)
          (e3.trans (q'.trans b2.symm)) e4 (e5 ▸ u₃) ab np (fun _ _ _ _ _ _ hc => by rw [sp.1] at hc; cases hc) r m
        refine ⟨a₃.trans a₄, y', t0, t1.trans e1, t2.trans e2, t3.trans e3, t4, t5, ?_⟩
        rw [t6, sp.1]
        exact Prod.ext e6 e7
      · refine mem_afterMend (x := (l.desk, φ)) p a₁.ok b j q' j' u ab np (fun i n g e got t hc => ?_) r m
        obtain ⟨w, o⟩ := pre i n g e got t hc
        have link : ∀ rid' k, l.s.stand i n = .going rid' k → rid' = rid := fun rid' k st => by
          subst hc
          simpa [SlotBatch.Prep.about, (bare_stand.2 rid' k).2 st] using ab
        obtain ⟨k', st⟩ : ∃ k', l.s.stand i n = .going rid k' := by
          subst hc
          unfold SlotBatch.Prep.about at ab
          dsimp only at ab
          split at ab
          · rename_i st; cases ab; exact ⟨_, (bare_stand.2 _ _).1 st⟩
          · cases ab
        obtain ⟨y', e', o⟩ := o rid k' st
        cases old y' e'
        exact ⟨link, w, o.trans (congrArg some (offerOf_same (s' := l.s) (s := SlotBatch.Prep.bare l.s) kn kn rid rfl rfl rfl _ _))⟩
    obtain ⟨a₂, y', t0, t1, t2, t3, t4, t5, t6⟩ := key
    have pg : r.1.2 rid = some y' := by rw [t0, update_self]
    have sn' : Low.seen ⟨r.1.2, r.2.1, r.2.2⟩ rid = namedAfter c rid y.R := by rw [← t6]; simp [Low.seen, pg]
    refine (assemble fine ((a₁.widen _).trans a₂) (fun r' n => by rw [t0, update_of_ne fun t => n (congrArg some t)])
      fun rid' e => ?_).imp id fun ⟨f, v⟩ => ⟨f, v, fun rid' n => ?_, ?_, ?_⟩
    · cases e
      exact ⟨y', pg, ⟨B, b, j, t3.trans q'⟩, t4, fun y'' e => old y'' e ▸ ⟨t1, t2⟩, t5⟩
    · by_cases t : rid' = rid
      · subst t; rw [sn', sn, namedAfter_other n]
      · simp [Low.seen, t0, update_of_ne t]
    · rintro rid' e B' rfl b' - lt
      cases ab
      cases b.symm.trans b'
      rw [sn] at lt
      rw [sn', sn, ← q']
      exact if_pos ⟨rfl, j', q' ▸ lt⟩
    · rintro rid' S B' rfl - -
      cases ab
      simp [pg]

theorem mem_adv {c : J.E.Adv} {l : Low J h} {r} (m : r ∈ (adv l₀ want c l).support) :
    ∃ x ∈ (lawWith (bot l₀ want) (SlotBatch.Prep.simulator (J.link h) J.π.reading J.D.A J.matching c l.pages) (l.desk, l.φ)).support,
      r.2 = ⟨x.1.2, x.2.1, x.2.2⟩ := by
  unfold adv mid under at m
  simp only [PMF.mem_support_map_iff] at m
  obtain ⟨_, ⟨x, m, rfl⟩, rfl⟩ := m
  refine ⟨x, ?_, rfl⟩
  unfold middle at m
  rw [lawWith_via] at m
  simp only [lawWith_call] at m
  exact m

theorem soft_call {l : Low J h} (fine : Fine l₀ l) {y : SlotBatch.Prep.Ask J.E (J.ρ h)}
    (step : ∀ r ∈ (bot l₀ want y (l.desk, l.φ)).support, Step none (l.desk, l.φ) r.2) {x}
    (m : x ∈ (lawWith (bot l₀ want) ((·, l.pages) <$> call (R := Ask.Ans) y) (l.desk, l.φ)).support) :
    After l₀ ⟨x.1.2, x.2.1, x.2.2⟩ (Soft l₀ l ⟨x.1.2, x.2.1, x.2.2⟩) := by
  obtain ⟨u, m', rfl⟩ := mem_lawWith_map.1 m
  rw [lawWith_call] at m'
  exact (assemble fine (step u m') (fun _ _ => rfl) (by simp)).imp id fun ⟨f, v⟩ => ⟨f, v, fun _ => rfl⟩

theorem lightStep : LightStep J h := by
  intro l₀ want c l light nh fine r m
  obtain ⟨x, m, e⟩ := mem_adv m
  rw [e]
  have ok := fine.ok.desk
  by_cases p : Plays c
  · rw [simulator_eq c p] at m
    refine (mem_body p fine (fun _ _ _ _ _ _ hc => by rw [hc] at light; exact light.elim) x m).imp id fun ⟨f, v, g⟩ =>
      ⟨f, ⟨v, fun rid => g.other rid fun _ hc => by rw [hc] at light; exact light⟩, g.shown⟩
  · cases c with
    | hash z => exact absurd rfl (nh z)
    | fix k => exact (soft_call fine (fun _ => bot_fix (x := (l.desk, l.φ)) ok) m).imp id fun ⟨f, v⟩ => ⟨f, v, by simp⟩
    | points => exact (soft_call fine (fun _ => bot_points (x := (l.desk, l.φ)) ok) m).imp id fun ⟨f, v⟩ => ⟨f, v, by simp⟩
    | go i n => exact (soft_call fine (fun _ => bot_go (x := (l.desk, l.φ)) ok) m).imp id fun ⟨f, v⟩ => ⟨f, v, by simp⟩
    | _ => exact absurd trivial p
theorem nameStep : NameStep J h := by
  intro l₀ want rid e l B b j lt fine r m
  obtain ⟨x, m, e'⟩ := mem_adv m
  rw [e']
  rw [simulator_eq (.name rid e) trivial] at m
  exact (mem_body (c := .name rid e) trivial fine (by simp) x m).imp id fun ⟨f, v, g⟩ =>
    ⟨f, v, fun rid' n => g.other rid' fun _ hc => n (by cases hc; rfl), g.name rid e B rfl b j lt⟩
theorem passStep : PassStep J h := by
  intro l₀ g i n e got pts l pre fine r m
  obtain ⟨x, m, e'⟩ := mem_adv m
  rw [e']
  rw [simulator_eq (.judge i n _) trivial] at m
  exact (mem_body (c := .judge i n _) trivial fine (fun _ _ _ _ _ _ hc => by cases hc; exact ⟨rfl, pre⟩) x m).imp id fun ⟨f, v, g⟩ =>
    ⟨f, v, fun rid => g.other rid (by simp)⟩
end ExactSeeds.Robust.Join.Proof.Miss
