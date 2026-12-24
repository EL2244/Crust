import SeedEngine.Proof.Game.MidFollowRun
/-! A run takes a view: the invariant. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem set_self (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G) : (Γ.set i n h).hist i n = some h := by simp [Ghost.set, put]

theorem set_ne (Γ : Ghost G) (h : Past G) (ne : (j, n') ≠ (i, n)) : (Γ.set i n h).hist j n' = Γ.hist j n' := by
  simp only [Ghost.set, put]
  by_cases a : j = i
  · subst a; rw [update_self, update_of_ne fun b => ne (by rw [b])]
  · rw [update_of_ne a]

theorem pending_runs_ne (s : G.Sim) (c : G.Copy) (T : G.Track) (ne : (j, n') ≠ (i, n)) : (pending s i n c T).runs j n' = s.runs j n' := by
  simp only [pending, put]
  by_cases a : j = i
  · subst a; rw [update_self, update_of_ne fun b => ne (by rw [b])]
  · rw [update_of_ne a]

section Move
variable {v : G.View} {y : G.Entry}

/-- Each old run has a new form, with the same name and a longer view. -/
theorem took_forward (hh : Γ.hist i n = some h) (t : Took h v) (hj : Γ.hist j n' = some h') :
    ∃ h'', (Γ.set i n (h.took v y)).hist j n' = some h'' ∧ h''.rid = h'.rid ∧ h''.L.req = h'.L.req ∧ h''.sent = h'.sent ∧
      h'.v.len ≤ h''.v.len ∧ (∀ r ≤ h'.v.len, h''.v.upto r = h'.v.upto r) := by
  by_cases e : (j, n') = (i, n)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain rfl : h = h' := Option.some.inj (hh.symm.trans hj)
    exact ⟨_, set_self .., t.rid, rfl, rfl, by show _ ≤ v.len; rw [t.len]; omega, fun r hr => t.upto hr⟩
  · exact ⟨h', by rw [set_ne _ _ e, hj], rfl, rfl, rfl, le_rfl, fun _ _ => rfl⟩

theorem took_cases (hj : (Γ.set i n (h.took v y)).hist j n' = some h') :
    (j = i ∧ n' = n ∧ h' = h.took v y) ∨ ((j, n') ≠ (i, n) ∧ Γ.hist j n' = some h') := by
  by_cases e : (j, n') = (i, n)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [set_self] at hj
    exact .inl ⟨rfl, rfl, (Option.some.inj hj).symm⟩
  · exact .inr ⟨e, by rwa [set_ne _ _ e] at hj⟩

theorem Closed.took {m' : Mid G} {rid : G.Dg} {z : G.Spot} (hh : Γ.hist i n = some h) (t : Took h v) (sent : h.sent = h.v.len + 1)
    (e : m'.1.sent = m.1.sent) (w : Closed m Γ rid z) : Closed m' (Γ.set i n (h.took v y)) rid z := by
  obtain ⟨j, n', h', a, b, c, d, f, g⟩ := w
  have dn : ∀ h : Past G, Done m.1 h z → Done m'.1 h z := fun h q => by unfold Done at *; rwa [e]
  by_cases q : (j, n') = (i, n)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
    obtain rfl : h = h' := Option.some.inj (hh.symm.trans a)
    exact ⟨j, n', _, set_self .., t.rid.trans b, c, d, f, g.imp_right fun g => ⟨g.1, dn _ ((t.done (by omega)).2 g.2)⟩⟩
  · exact ⟨j, n', h', by rw [set_ne _ _ q, a], b, c, d, f, g.imp_right fun g => ⟨g.1, dn _ g.2⟩⟩

variable {rid rid' : G.Dg} {c : G.Copy} {T₀ : G.Track} {B₀ : G.Record} {lg op}

theorem started_took (hh : Γ.hist i n = some h) (t : Took h v) :
    (∃ n' h', (Γ.set i n (h.took v y)).hist j n' = some h' ∧ h'.rid = rid) ↔ ∃ n' h', Γ.hist j n' = some h' ∧ h'.rid = rid := by
  constructor
  · rintro ⟨n', h', a, b⟩
    rcases took_cases a with ⟨rfl, rfl, rfl⟩ | ⟨-, q⟩
    · exact ⟨_, h, hh, t.rid.symm.trans b⟩
    · exact ⟨n', h', q, b⟩
  · rintro ⟨n', h', a, b⟩
    obtain ⟨h'', q, r, -⟩ := took_forward (y := y) hh t a
    exact ⟨n', h'', q, r.trans b⟩

/-- A name whose record, track, log and drawn stream stay. -/
theorem NameOk.still (w : NameOk X M m Γ rid' B T) (hh : Γ.hist i n = some h) (hl : m.1.runs i n = .live (copy h.L))
    (t : Took h v) (sent : h.sent = h.v.len + 1) (hlg : (m.2.1.shift rid B₀ lg op).log rid' = m.2.1.log rid')
    (hop : (m.2.1.shift rid B₀ lg op).opened rid' = m.2.1.opened rid')
    (hB : (m.2.1.shift rid B₀ lg op).F.records rid' = m.2.1.F.records rid') :
    NameOk X M (pending m.1 i n c T₀, m.2.1.shift rid B₀ lg op, m.2.2) (Γ.set i n (h.took v y)) rid' B T := by
  refine { w with
    started := fun j => ⟨(w.started j).1.trans (started_took hh t).symm, (w.started j).2⟩
    stage := ?_, main := ?_, calm := ?_, doom := ?_, spoil := ?_, recorded := ?_, logged := ?_, matched := ?_, first := ?_ }
  · obtain ⟨a, b, c, d, e⟩ := w.stage
    refine ⟨a, b, c, d, e.imp_right fun ⟨j, n', h', q1, q2, q3, q4⟩ => ?_⟩
    obtain ⟨h'', r1, r2, r3, -, r5, -⟩ := took_forward (y := y) hh t q1
    exact ⟨j, n', h'', r1, r2.trans q2, by rw [Past.P, r3]; exact q3, q4.trans r5⟩
  · refine w.main.imp_right fun ⟨j, n', h', q1, q2, q3, q4, q5⟩ => ?_
    obtain ⟨h'', r1, r2, r3, -, r5, r6⟩ := took_forward (y := y) hh t q1
    exact ⟨j, n', h'', r1, r2.trans q2, by rw [Past.P, r3]; exact q3, by rw [r6 _ q5]; exact q4, q5.trans r5⟩
  · intro d
    have := w.calm d
    dsimp only
    rw [hlg]; exact this
  · refine fun d => (w.doom d).imp_left fun ⟨j, n', h', r, q1, q2, q3, q4, q5, q6⟩ => ?_
    obtain ⟨h'', r1, r2, r3, -, r5, r6⟩ := took_forward (y := y) hh t q1
    exact ⟨j, n', h'', r, r1, r2.trans q2, by rw [Past.P, r3]; exact q3, q4.trans r5, q5, by rw [r6 _ q4]; exact q6⟩
  · have := w.spoil
    dsimp only
    rw [hop]
    revert this
    cases T.spoil with
    | none => exact id
    | some W =>
      rintro ⟨a, b, c, d, e, f, g1, g2, g3⟩
      refine ⟨a, b, c, d, e, f, g1, g2, ?_⟩
      simp only [worlds, if_true] at g3 ⊢
      rw [hB]; exact g3
  · exact fun z b q => (w.recorded z b q).imp_right (Or.imp_left (Closed.took hh t sent rfl))
  · dsimp only; rw [hlg]; exact w.logged
  · dsimp only; rw [hlg]; exact w.matched
  · intro g ys q
    obtain ⟨u, a1, a2, a3, a4, a5, a6, ⟨j, n', h', out, b1, b2, b3, b4⟩, a7⟩ := w.first g ys q
    have ne : (j, n') ≠ (i, n) := fun e => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [hl] at b3; cases b3
    exact ⟨u, a1, a2, a3, a4, a5, a6, ⟨j, n', h', out, by rw [set_ne _ _ ne, b1], b2, by rw [← b3]; exact pending_runs_ne _ _ _ ne, b4⟩, a7⟩

variable {e e' : G.Replies} {k k' : ℕ} {sp d : Prop} {mv : G.View} {rc sw}

/-- The run has taken the view, and the record and track of its name have moved. -/
theorem Inv.moved (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hl : m.1.runs i n = .live (copy h.L))
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (lt : h.v.len < h.P.last)
    (hy : m.2.1.F.entry i n = some fun _ => y) (leads : Leads X m.2.2.tab h.P h.rid v) (t : Took h v)
    (own : ∀ z, h.P.when z = v.len → h.P.owner z = some i → h.P.reply v.seen z = h.L.sent z)
    (prep : ∀ z, h.P.when z ≠ 0 → h.P.owner z = some i → i ∈ h.P.preparers)
    (test : v.len ≤ h.P.depth → h.P.test v.len (h.P.pub (h.P.replies v.seen))) (clear : i ∈ h.P.preparers → Clear h.P v.seen)
    (hrc : ∀ y b, T.record y = some b → rc y = some b) (hlg : ∀ y l, m.2.1.log h.rid y = some l → lg y = some l)
    (hsw : sw = none → T.spoil = none)
    (mine : i ∈ h.P.preparers → min v.len h.P.span ≤ k' ∧ (¬ d → v = mv.upto v.len ∧ v.len ≤ mv.len))
    (others : ∀ j n' h', (j, n') ≠ (i, n) → Γ.hist j n' = some h' → h'.rid = h.rid → j ∈ h'.P.preparers →
      min h'.v.len h'.P.span ≤ k' ∧ (¬ d → h'.v = mv.upto h'.v.len ∧ h'.v.len ≤ mv.len))
    (name : NameOk X M (pending m.1 i n (copy (h.took v y).L) (retracked T mv d k' e' rc sw),
      m.2.1.shift h.rid (renamed B e k sp) lg op, m.2.2) (Γ.set i n (h.took v y)) h.rid (renamed B e k sp)
      (retracked T mv d k' e' rc sw)) :
    Inv X M (pending m.1 i n (copy (h.took v y).L) (retracked T mv d k' e' rc sw),
      m.2.1.shift h.rid (renamed B e k sp) lg op, m.2.2) (Γ.set i n (h.took v y)) (some (i, n)) := by
  obtain ⟨B₁, T₁, b1, t1, w⟩ := hs.run i n h hh
  obtain rfl : B = B₁ := Option.some.inj (hB.symm.trans b1)
  obtain rfl : T = T₁ := Option.some.inj (hT.symm.trans t1)
  have st := w.state
  rw [hl] at st
  have s0 : h.sent ≠ 0 := by simpa using st.2.1
  have sent : h.sent = h.v.len + 1 := by simpa [s0] using w.count
  have rec0 : (m.2.1.shift h.rid (renamed B e k sp) lg op).F.records h.rid = some (renamed B e k sp) := by
    simp [Vault.shift, Func.note]
  have rec1 : ∀ r, r ≠ h.rid → (m.2.1.shift h.rid (renamed B e k sp) lg op).F.records r = m.2.1.F.records r :=
    fun r a => update_of_ne a ..
  have tr0 : ∀ T₀, (pending m.1 i n (copy (h.took v y).L) T₀).tracks h.rid = some T₀ := fun T₀ => by
    show update _ v.rid _ _ = _
    rw [t.rid]; exact update_self ..
  have tr1 : ∀ T₀ r, r ≠ h.rid → (pending m.1 i n (copy (h.took v y).L) T₀).tracks r = m.1.tracks r := fun T₀ r a => by
    show update _ v.rid _ _ = _
    rw [t.rid]; exact update_of_ne a ..
  have lg0 : (m.2.1.shift h.rid (renamed B e k sp) lg op).log h.rid = lg := by simp [Vault.shift]
  have lg1 : ∀ r, r ≠ h.rid → (m.2.1.shift h.rid (renamed B e k sp) lg op).log r = m.2.1.log r := fun r a => update_of_ne a ..
  have op1 : ∀ r, r ≠ h.rid → (m.2.1.shift h.rid (renamed B e k sp) lg op).opened r = m.2.1.opened r :=
    fun r a => update_of_ne a ..
  refine ⟨{ hs.base with salt := ?_, once := ?_ }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.holds⟩
  · intro j a q
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hs.base.salt j a q
    refine ⟨q1, q2, q3, q4, ?_, fun n' h' r => ?_⟩
    · rw [set_ne _ _ fun z => ?_]
      · exact q5
      · obtain ⟨rfl, z⟩ := Prod.mk.inj z
        erw [z, hh] at q5; cases q5
    · rcases took_cases r with ⟨rfl, rfl, rfl⟩ | ⟨-, r⟩
      exacts [q6 _ h hh, q6 _ _ r]
  · intro j a b h1 h2 r1 r2 q
    rcases took_cases r1 with ⟨rfl, rfl, rfl⟩ | ⟨-, s1⟩ <;> rcases took_cases r2 with ⟨z, rfl, rfl⟩ | ⟨-, s2⟩
    · rfl
    · exact hs.base.once _ _ _ h _ hh s2 q
    · subst z; exact hs.base.once _ _ _ _ h s1 hh q
    · exact hs.base.once _ _ _ _ _ s1 s2 q
  · intro j n' h' r
    rcases took_cases r with ⟨rfl, rfl, rfl⟩ | ⟨ne, r⟩
    · refine ⟨_, _, by rw [show (h.took v y).rid = h.rid from t.rid]; exact rec0,
        by rw [show (h.took v y).rid = h.rid from t.rid]; exact tr0 _, ?_⟩
      exact w.took hl lt hy leads t own prep test clear hrc (fun y l q => by rw [lg0]; exact hlg y l q) hsw mine
    · obtain ⟨B₂, T₂, b2, t2, w2⟩ := hs.run j n' h' r
      by_cases z : h'.rid = h.rid
      · rw [z] at b2 t2
        obtain rfl : B = B₂ := Option.some.inj (hB.symm.trans b2)
        obtain rfl : T = T₂ := Option.some.inj (hT.symm.trans t2)
        refine ⟨_, _, by rw [z]; exact rec0, by rw [z]; exact tr0 _, ?_⟩
        exact w2.other ne hrc (fun y l q => by rw [z, lg0]; rw [z] at q; exact hlg y l q) hsw (others j n' h' ne r z)
      · refine ⟨B₂, T₂, (rec1 _ z).trans b2, (tr1 _ _ z).trans t2, ?_⟩
        exact w2.other (e := B₂.named) (k := B₂.stage) (sp := B₂.spoiled) (mv := T₂.main) (d := T₂.doomed) (k' := T₂.stage)
          (e' := T₂.named) (rc := T₂.record) (sw := T₂.spoil) ne (fun _ _ q => q) (fun y l q => by rw [lg1 _ z]; exact q) id w2.main
  · intro j n' r
    have ne : (j, n') ≠ (i, n) := fun z => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
      rw [set_self] at r; cases r
    rw [set_ne _ _ ne] at r
    obtain ⟨a, b, c, -⟩ := hs.idle j n' r
    exact ⟨(pending_runs_ne _ _ _ ne).trans a, b, c, fun z => ne (Option.some.inj z).symm⟩
  · intro r B₂ q
    by_cases z : r = h.rid
    · subst z
      obtain rfl := Option.some.inj (rec0.symm.trans q)
      exact ⟨_, tr0 _, name⟩
    · obtain ⟨T₂, t2, w2⟩ := hs.name r B₂ ((rec1 _ z).symm.trans q)
      exact ⟨T₂, (tr1 _ _ z).trans t2, w2.still hh hl t sent (lg1 _ z) (op1 _ z) (rec1 _ z)⟩
  · intro r q
    have z : r ≠ h.rid := fun z => by subst z; cases rec0.symm.trans q
    obtain ⟨a, b, c, d⟩ := hs.blank r ((rec1 _ z).symm.trans q)
    exact ⟨(tr1 _ _ z).trans a, fun y => (congrFun (lg1 _ z) y).trans (b y), c, (op1 _ z).trans d⟩
  · intro r g j
    refine (hs.sent r g j).trans ⟨fun ⟨n', h', a, b, c, d, f, q⟩ => ?_, fun ⟨n', h', a, b, c, d, f, q⟩ => ?_⟩
    · by_cases z : (j, n') = (i, n)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
        obtain rfl : h = h' := Option.some.inj (hh.symm.trans a)
        exact ⟨n', _, set_self .., b, c, d, f, by rw [t.label (by omega)]; exact q⟩
      · exact ⟨n', h', by rw [set_ne _ _ z, a], b, c, d, f, q⟩
    · rcases took_cases a with ⟨rfl, rfl, rfl⟩ | ⟨-, a⟩
      · exact ⟨_, h, hh, b, c, d, f, by rw [t.label (by have : r ≤ h.sent := d; omega)] at q; exact q⟩
      · exact ⟨n', h', a, b, c, d, f, q⟩
  · intro g j
    refine (hs.told g j).trans ⟨fun ⟨n', h', a, b, c, q⟩ => ?_, fun ⟨n', h', a, b, c, q⟩ => ?_⟩
    · refine ⟨n', h', ?_, b, c, q⟩
      rw [set_ne _ _ fun z => ?_, a]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
      obtain rfl : h = h' := Option.some.inj (hh.symm.trans a)
      omega
    · rcases took_cases a with ⟨rfl, rfl, rfl⟩ | ⟨-, a⟩
      · have : h.sent = h.P.last + 1 := c
        omega
      · exact ⟨n', h', a, b, c, q⟩
  · intro g q
    obtain ⟨r, B₂, ys, a, b⟩ := hs.made g q
    by_cases z : r = h.rid
    · subst z
      obtain rfl : B = B₂ := Option.some.inj (hB.symm.trans a)
      exact ⟨_, _, ys, rec0, b⟩
    · exact ⟨r, B₂, ys, (rec1 _ z).trans a, b⟩
end Move

end SeedEngine.Proof.Game
