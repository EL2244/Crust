import RobustTools.Proof.BatchToTurnsMoves
/-! The acts of the core that send a round or take the outputs come in turn. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}
  {c : Runs G} {s : Hy E} {h : E.Sim} {R : G.Real} {a : Aux G} {T T₀ : Tape G} {tb : Tb₁ E} {i : G.H} {n : ℕ} {u : Course G} {α : Type}

/-- The state with the copies of the runs. -/
def seen (h : E.Sim) (R : G.Real) : E.Sim := { h with base := { h.base with runs := mirrors R } }

theorem mem_pure_up {q : Plus G} {st : RS G × Tb₁ E} {r y} (e : plusReal E.entry X M q st.1 = .pure y)
    (hr : r ∈ (lawWith (below X M) (up₁ q) st).support) : r.1 = y.1 ∧ r.2.1 = y.2 := by
  have := mem_up hr
  rw [e, PMF.mem_support_pure_iff] at this
  exact Prod.mk.inj this

theorem mem_done {p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)} {st r} (hr : r ∈ (lawWith (below X M) (doneH up₁ s p) st).support) :
    (s.flag → r.1.2.flag) ∧ ∃ x ∈ (lawWith (below X M) p st).support, r.1.1 = x.1.1 ∧ r.2.1 = x.2.1 ∧
      r.1.2.sim = seen x.1.2.1 x.2.1.1.1 ∧ (¬ r.1.2.flag → Sane X M x.2.1.1) ∧ (r.1.2.odd ↔ s.odd ∨ x.1.2.2) := by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨l, hl, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨b, hb, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨l₁, l₂⟩ := mem_pure_up (y := (_, x.2.1)) rfl hl
  obtain ⟨b₁, b₂⟩ := mem_pure_up (y := (_, l.2.1)) rfl hb
  obtain rfl := mem_lawWith_pure.1 hy
  obtain rfl := mem_lawWith_pure.1 hr
  dsimp only at *
  replace b₁ := b₁.trans (congrArg (fun z : RS G => ¬ Sane X M z.1) l₂)
  exact ⟨.inl, x, hx, rfl, b₂.trans l₂, by rw [l₁]; rfl, fun q => not_not.1 fun z => q (.inr (b₁.mpr z)), .rfl⟩

theorem mem_keep {o P} {st : RS G × Tb₁ E} {r} (hr : r ∈ (lawWith (below X M) (keep up₁ i h o P) st).support) :
    r.2.1.1.1 = st.1.1.1 ∧ r.2.1.2 = st.1.2 ∧ Grows st.1.1.2.tab r.2.1.1.2.tab ∧ (r.1 = h ∨ ∃ v m z, o = some (v, some m) ∧
      r.1 = { h with said := (i, v, z, m) :: h.said } ∧ Coined r.2.1.1.2.tab P i (v.len + 1) v.now m z) := by
  rcases o with _ | ⟨v, _ | m⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨rfl, rfl, .refl _, .inl rfl⟩
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨rfl, rfl, .refl _, .inl rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    split_ifs at hx with d
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
      rw [grow_pure] at hy
      obtain ⟨a₁, a₂, hy⟩ := mem_hashes _ hy
      obtain ⟨w, p, -⟩ := mem_grow_pure hy
      refine ⟨a₁, a₂, (lift_grows hy :), .inr ⟨v, m, _, rfl, rfl, ?_⟩⟩
      rw [Coined, if_pos d]
      exact ⟨_, w.congr fun k hk => let ⟨_, _, b⟩ := p k hk; b⟩
    · obtain rfl := mem_lawWith_pure.1 hx
      exact ⟨rfl, rfl, .refl _, .inr ⟨v, m, _, rfl, rfl, by rw [Coined, if_neg d]⟩⟩

theorem Sends.said {t : Tb G} {L : G.Live} {w j y m z} (k : Sends t L w j y m) (b : Coined t L.req.prog j (L.view.len + 1) L.view.now m z) :
    L.message w j y z = m := by
  obtain ⟨z', e, d⟩ := k
  unfold Coined at b d
  split_ifs at b d
  · obtain ⟨_, b⟩ := b
    obtain ⟨_, d⟩ := d
    rw [(b.unique d fun _ _ => rfl).2, ← e]
  · rw [b, ← d, ← e]

/-- What an act leaves: it came in turn, the course may be put, and no reason has changed. -/
structure Next (X : G.Profile) (M : G.Program → G.Matching) (c : Runs G) (s : Hy E) (R : G.Real) (s' : Hy E) (st : RS G) : Prop where
  odd : s'.odd → s.odd
  link : Link E X M c s'.sim st.1.1 st.2 st.1.2
  back : Back R st.1.1
  verdict : s'.sim.verdict = s.sim.verdict
  world : s'.sim.world = s.sim.world
  shown : s'.sim.shown = s.sim.shown

/-- The engine has sent for a run that is not spoiled. -/
theorem Link.sent (f : Fine E X M) (k : Link E X M c h R a T) (e : c i n = some u) {L : G.Live} (l : living (R.runs i n) = some L)
    {u' : Course G} {R' : G.Real} {T' : Tape G} {h' : E.Sim} {o : Option G.Msg} (sane : Sane X M (R', T')) (g : Grows T.tab T'.tab)
    (hid : R'.hid = R.hid) (known : R'.known = R.known) (store : R'.store = R.store) (rid : u'.view.rid = u.view.rid) (lr : L.view.rid = u.view.rid)
    (runs : R'.runs = put R.runs i n (.live { L with view := u'.view, sent := o.getD L.sent })) (req : u'.req = u.req)
    (sends : ∀ m, o = some m → Sends T'.tab { L with view := u'.view } (R.table L.req.prog) i E.entry m)
    (kept : h' = h ∨ ∃ v m z, some (u'.view, o) = some (v, some m) ∧ h' = { h with said := (i, v, z, m) :: h.said } ∧
      Coined T'.tab L.req.prog i (v.len + 1) v.now m z) (tied : Tied E X h R' T'.tab i n u') :
    Back R R' ∧ Link E X M (put c i n (some u')) (seen h' R') R' a T' ∧ h'.verdict = h.verdict ∧ h'.world = h.world ∧ h'.shown = h.shown := by
  have back : Back R R' := .put hid known store runs fun L' q => ⟨L, l, by cases q; exact lr.trans rid.symm, fun _ => by cases q; rfl⟩
  have other (j n') (q : ¬ (j = i ∧ n' = n)) : R'.runs j n' = R.runs j n' := by rw [runs, Plain.put_ne _ _ q]
  rcases kept with rfl | ⟨v, m, z, q, rfl, b⟩
  · exact ⟨back, k.move e sane g back (fun j n' q => ⟨other j n' q, rfl⟩) rfl rfl rfl rid req (tied.congr (.refl _) rfl rfl rfl)
      fun _ _ _ _ q => .inl q, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
    refine ⟨back, k.move e sane g back (fun j n' q => ⟨other j n' q, rfl⟩) rfl rfl rfl rid req (tied.congr (.refl _) rfl rfl rfl)
      fun j v z' msg q => ?_, rfl, rfl, rfl⟩
    rcases List.mem_cons.1 q with q | q
    · cases q
      refine .inr ⟨rfl, rid, fun n' L' x y => ?_⟩
      obtain ⟨-, rfl⟩ := sane.same_run f.profile x (L' := { L with view := u'.view, sent := m }) (by show living (R'.runs i n) = _; rw [runs, Plain.put_self]; rfl) y
      rw [back.table]
      exact (sends m rfl).said b
    · exact .inl q

/-- A run of a spoiled batch has moved. -/
theorem Link.moved (k : Link E X M c h R a T) (e : c i n = some u) (w : h.world u.view.rid ≠ none) {u' : Course G} {T' : Tape G} {L' : G.Live}
    (sane : Sane X M (R, T')) (g : Grows T.tab T'.tab) (rid : u'.view.rid = u.view.rid) (req : u'.req = u.req) (p : u'.phase ≠ .ready)
    (lq : L'.req = u'.req) (lv : L'.view = u'.view) (leads : Leads X T'.tab u.req.prog u.view.rid u'.view) (zero : u'.phase ≠ .joining)
    (live : u'.phase = .live → u'.view.len < u.req.prog.last) (shut : Shut u'.phase → u'.view.len = u.req.prog.last)
    (chain : 1 ≤ u'.view.len → ∃ e a, T'.tab (.chain 1 u.view.rid e) = some a ∧ a.1 = (u'.view.upto 1).now ∧ u'.notes = E.notes e) :
    Link E X M (put c i n (some u')) (seen { h with runs := put h.runs i n (some L') } R) R a T' := by
  have t := k.tied _ _ _ e
  obtain ⟨L, l₁, l₂, -⟩ := t.base (t.own w).1
  refine k.move e sane g (.of_runs rfl rfl rfl rfl) (fun j n' q => ⟨rfl, Plain.put_ne _ _ q⟩) rfl rfl rfl rid req ?_ fun _ _ _ _ q => .inl q
  rw [← rid] at w
  exact ⟨req ▸ rid ▸ t.name.imp fun _ x => ⟨x.1, g _ _ x.2⟩, req ▸ rid ▸ leads, req ▸ t.mem, rid ▸ t.rid,
    fun _ => ⟨L, l₁, req ▸ l₂, fun z => absurd z w⟩, fun z => absurd z w, fun _ => ⟨p, L', Plain.put_self .., lq, lv⟩,
    fun z => absurd z zero, req ▸ live, req ▸ shut, rid ▸ chain⟩

theorem go_next (f : Fine E X M) (k : Link E X M c s.sim R a T) (g : Grows T.tab T₀.tab) (e : c i n = some u) (p : u.phase = .joining)
    (all : AllIn (mirrors R) u.req.prog u.view.rid) {r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ drawn).go i n s) (((R, T₀), a), tb)).support) (ok : ¬ r.1.2.flag) :
    Next X M (put c i n (some { u with phase := .live, rounds := 1 })) s R r.1.2 r.2.1 := by
  have t := k.tied _ _ _ e
  have lt : u.view.len < u.req.prog.last := (t.zero p).trans_lt (one_le_last (k.shape f e).1)
  obtain ⟨-, x, hx, -, e₂, e₃, sane, e₄⟩ := mem_done hr
  replace sane := sane ok
  rw [e₂]
  by_cases w : s.sim.world u.view.rid = none
  · obtain ⟨L, l₁, l₂, l₃⟩ := t.base (by rw [p]; nofun)
    obtain ⟨lv, lj, -⟩ := l₃ w
    simp only [(t.calm w).1, k.copies, mirrors, lj p, mirror, copy, lv, w, ne_eq, not_true, if_false] at hx
    obtain ⟨o, ho, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨g₁, a₁, m, J, o₁, sends, r₁⟩ := mem_enter (lj p) ⟨by rw [k.spoiled, lv]; exact not_not.2 w, l₂ ▸ lv ▸ all⟩ (l₂ ▸ lv ▸ lt) (mem_up ho)
    obtain ⟨y₁, y₂, g₂, kept⟩ := mem_keep hy
    dsimp only at *
    have runs : y.2.1.1.1.runs = put R.runs i n (.live { L with view := u.view, sent := (some m).getD L.sent }) := by rw [y₁, r₁, ← lv]; rfl
    have g₃ := (g.trans g₁).trans g₂
    obtain ⟨b, lk, v₁, v₂, v₃⟩ := k.sent f e l₁ (u' := { u with phase := .live, rounds := 1 }) (o := some m) sane g₃ (by rw [y₁, r₁])
      (by rw [y₁, r₁]) (by rw [y₁, r₁]) rfl (by rw [lv]) runs rfl (fun m' q => Option.some.inj q ▸ lv ▸ sends.mono g₂) (lv ▸ o₁ ▸ kept)
      ⟨t.name.imp fun _ x => ⟨x.1, g₃ _ _ x.2⟩, t.leads.mono g₃, t.mem, by rw [runs, Plain.put_self]; rfl,
        fun _ => ⟨{ L with view := u.view, sent := m }, by rw [runs, Plain.put_self]; rfl, l₂, fun _ => ⟨rfl, nofun, fun _ => by rw [runs, Plain.put_self]; rfl⟩⟩,
        fun _ => ⟨(t.calm w).1, nofun⟩, fun z => absurd w z, nofun, fun _ => lt, (by rintro (z | z | z) <;> cases z),
        fun z => absurd (t.zero p) (by dsimp only at z; omega)⟩
    exact ⟨fun z => (e₄.1 z).resolve_right (by rw [o₁]; nofun), by rw [e₃, y₂, a₁]; exact lk, b, e₃ ▸ v₁, e₃ ▸ v₂, e₃ ▸ v₃⟩
  · obtain ⟨-, L, l₁, l₂, l₃⟩ := t.own w
    simp only [l₁] at hx
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨y₁, y₂, hy⟩ := mem_hashes _ hy
    obtain ⟨q₁, q₂, -⟩ := mem_speaks hy
    have g₃ := g.trans (lift_grows hy :)
    dsimp only at *
    have := k.moved e w (u' := { u with phase := .live, rounds := 1 }) (y₁ ▸ sane) g₃ rfl rfl nofun (q₁.trans l₂) (q₂.trans l₃)
      (t.leads.mono g₃) nofun (fun _ => lt) (by rintro (z | z | z) <;> cases z) fun z => absurd (t.zero p) (by dsimp only at z; omega)
    exact ⟨fun z => (e₄.1 z).resolve_right id, by rw [e₃, y₁, y₂]; exact this, y₁ ▸ .of_runs rfl rfl rfl rfl, e₃ ▸ rfl, e₃ ▸ rfl, e₃ ▸ rfl⟩

theorem Heard.notes {t : Tb G} {P e v} (d : Heard X t P u.view e v) (l : Leads X t P u.view.rid u.view)
    (old : 1 ≤ u.view.len → ∃ e a, t (.chain 1 u.view.rid e) = some a ∧ a.1 = (u.view.upto 1).now ∧ u.notes = E.notes e) :
    ∃ e' a, t (.chain 1 u.view.rid e') = some a ∧ a.1 = (v.upto 1).now ∧ (if u.view.len = 0 then E.notes e else u.notes) = E.notes e' := by
  split_ifs with z
  · obtain ⟨b, x, y⟩ := d.chain
    have : u.view.now = u.view.rid := by simp [View.now, List.length_eq_zero_iff.1 z]
    exact ⟨e, b, by rw [← this, ← x, z], by rw [upto_of_le (by rw [d.len, z]), y], rfl⟩
  · obtain ⟨e', b, x, y, q⟩ := old (by omega)
    refine ⟨e', b, x, y.trans ?_, q⟩
    rw [← d.pre]
    simp only [View.upto, List.take_take]
    rw [min_eq_left (by omega)]

/-- The course after a reply. -/
def after (E : Extra G) (u : Course G) (e : G.Str) : Option (G.View × Option G.Msg) → Course G
  | none => { u with phase := .failed }
  | some (v, some _) => { u with view := v, rounds := u.rounds + 1, notes := if u.view.len = 0 then E.notes e else u.notes }
  | some (v, none) => { u with view := v, phase := .closing, notes := if u.view.len = 0 then E.notes e else u.notes }

theorem reply_next (f : Fine E X M) (k : Link E X M c s.sim R a T) (g : Grows T.tab T₀.tab) (e : c i n = some u) (p : u.phase = .live) {str r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ drawn).reply i n str s) (((R, T₀), a), tb)).support) (ok : ¬ r.1.2.flag) :
    Next X M (put c i n (some (after E u str r.1.1))) s R r.1.2 r.2.1 ∧ (after E u str r.1.1).view.rid = u.view.rid := by
  have t := k.tied _ _ _ e
  have lt := t.live p
  have jd : Joined u.phase := by rw [p]; exact ⟨nofun, nofun⟩
  have lens {t' v} {o : Option G.Msg} (d : Heard X t' u.req.prog u.view str v) (q : o = none ↔ ¬ v.len < u.req.prog.last) :
      let u' := after E u str (some (v, o))
      u'.view = v ∧ u'.req = u.req ∧ (u'.phase = .live ∨ u'.phase = .closing) ∧ (u'.phase = .live → v.len < u.req.prog.last) ∧
        (Shut u'.phase → v.len = u.req.prog.last) ∧ u'.notes = if u.view.len = 0 then E.notes str else u.notes := by
    cases o with
    | none => exact ⟨rfl, rfl, .inr rfl, nofun, fun _ => le_antisymm d.leads.len_le (not_lt.1 (q.1 rfl)), rfl⟩
    | some m => exact ⟨rfl, rfl, .inl p, fun _ => not_not.1 fun z => (nomatch q.2 z),
        (by rintro (z | z | z) <;> exact nomatch p.symm.trans z), rfl⟩
  obtain ⟨-, x, hx, e₁, e₂, e₃, sane, e₄⟩ := mem_done hr
  replace sane := sane ok
  rw [e₁, e₂]
  by_cases w : s.sim.world u.view.rid = none
  · obtain ⟨L, l₁, l₂, l₃⟩ := t.base (by rw [p]; nofun)
    obtain ⟨lv, -, lj⟩ := l₃ w
    simp only [(t.calm w).1, k.copies, mirrors, lj jd, mirror, copy, lv, w, ne_eq, not_true, if_false] at hx
    obtain ⟨o, ho, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨g₁, a₁, spec⟩ := mem_hear (lj jd) (by rw [k.spoiled, lv]; exact not_not.2 w) (l₂ ▸ lv ▸ t.leads.mono g) (l₂ ▸ lv ▸ lt) (mem_up ho)
    obtain ⟨y₁, y₂, g₂, kept⟩ := mem_keep hy
    have g₃ := (g.trans g₁).trans g₂
    have odd : r.1.2.odd → s.odd := fun z => (e₄.1 z).resolve_right (not_not.2 (l₂ ▸ lt))
    obtain ⟨o, st⟩ := o
    rcases o with _ | ⟨v, o⟩ <;> dsimp only at *
    · rw [show y.1 = s.sim from kept.resolve_right fun ⟨_, _, _, z, _⟩ => nomatch z] at e₃
      have k' : Link E X M c (seen s.sim R) R a y.2.1.1.2 := k.stay (spec ▸ y₁ ▸ sane) g₃ rfl rfl (fun _ _ => rfl) rfl k.known rfl rfl rfl
      have t' := k'.tied _ _ _ e
      refine ⟨⟨odd, ?_, y₁ ▸ spec ▸ .of_runs rfl rfl rfl rfl, e₃ ▸ rfl, e₃ ▸ rfl, e₃ ▸ rfl⟩, rfl⟩
      rw [e₃, y₁, y₂, a₁, spec]
      exact k'.phase e rfl rfl ⟨t'.name, t'.leads, t'.mem, t'.rid, fun _ => ⟨L, l₁, l₂, fun _ => ⟨lv, nofun, fun _ => lj jd⟩⟩,
        fun z => ⟨(t'.calm z).1, nofun⟩, fun z => absurd w z, nofun, nofun, (by rintro (z | z | z) <;> cases z), t'.chain⟩
    · obtain ⟨d, q, sends, r₁⟩ := spec
      rw [l₂, lv] at d
      rw [l₂] at q
      replace d := d.mono g₂
      obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := lens d q
      generalize after E u str (some (v, o)) = u' at *
      subst u₁
      have runs : y.2.1.1.1.runs = put R.runs i n (.live { L with view := u'.view, sent := o.getD L.sent }) := by rw [y₁, r₁]
      obtain ⟨b, lk, v₁, v₂, v₃⟩ := k.sent f e l₁ (u' := u') (o := o) sane g₃ (by rw [y₁, r₁]) (by rw [y₁, r₁]) (by rw [y₁, r₁]) d.rid
        (by rw [lv]) runs u₂ (fun m q => (sends m q).mono g₂) kept
        ⟨u₂ ▸ d.rid ▸ t.name.imp fun _ x => ⟨x.1, g₃ _ _ x.2⟩, u₂ ▸ d.rid ▸ d.leads, u₂ ▸ t.mem, by rw [runs, Plain.put_self]; rfl,
          fun _ => ⟨{ L with view := u'.view, sent := o.getD L.sent }, by rw [runs, Plain.put_self]; rfl, u₂ ▸ l₂, fun _ => ⟨rfl, (by rcases u₃ with z | z <;> rw [z] <;> nofun),
            fun _ => by rw [runs, Plain.put_self]⟩⟩, fun _ => ⟨(t.calm w).1, by rcases u₃ with z | z <;> rw [z] <;> nofun⟩,
          fun z => absurd (d.rid ▸ w) z, (by rcases u₃ with z | z <;> rw [z] <;> nofun), u₂ ▸ u₄, u₂ ▸ u₅,
          fun _ => u₆ ▸ d.rid ▸ d.notes (t.leads.mono g₃) (t.congr g₃ rfl rfl rfl : Tied E X s.sim R _ i n u).chain⟩
      exact ⟨⟨odd, by rw [e₃, y₂, a₁]; exact lk, b, e₃ ▸ v₁, e₃ ▸ v₂, e₃ ▸ v₃⟩, d.rid⟩
  · obtain ⟨-, L, l₁, l₂, l₃⟩ := t.own w
    simp only [l₁] at hx
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨y₁, y₂, hy⟩ := mem_hashes _ hy
    obtain ⟨q₁, spec⟩ := mem_hears (l₂ ▸ l₃ ▸ t.leads.mono g) (l₂ ▸ l₃ ▸ lt) hy
    have g₃ := g.trans (lift_grows hy :)
    have t' : Tied E X s.sim R _ i n u := t.congr g₃ rfl rfl rfl
    have last {u' : Course G} (lk : Link E X M (put c i n (some u')) (seen { s.sim with runs := put s.sim.runs i n (some y.1.2) } R) R a y.2.1.1.2) :
        Next X M (put c i n (some u')) s R r.1.2 y.2.1 := ⟨fun z => (e₄.1 z).resolve_right (not_not.2 (l₂ ▸ l₃ ▸ lt)),
      by rw [e₃]; dsimp only; rw [y₁, y₂]; exact lk, y₁ ▸ .of_runs rfl rfl rfl rfl, e₃ ▸ rfl, e₃ ▸ rfl, e₃ ▸ rfl⟩
    obtain ⟨⟨o, L'⟩, st⟩ := y
    rcases o with _ | ⟨v, o⟩ <;> dsimp only at *
    · exact ⟨last (k.moved e w (y₁ ▸ sane) g₃ rfl rfl nofun (q₁.trans l₂) (spec ▸ l₃) t'.leads nofun nofun
        (by rintro (z | z | z) <;> cases z) t'.chain), rfl⟩
    · obtain ⟨q₂, d, q⟩ := spec
      rw [l₂, l₃] at d
      rw [l₂] at q
      obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := lens d q
      generalize after E u str (some (v, o)) = u' at *
      subst u₁
      exact ⟨last (k.moved e w (y₁ ▸ sane) g₃ d.rid u₂ (by rcases u₃ with z | z <;> rw [z] <;> nofun) (q₁.trans (l₂.trans u₂.symm)) q₂ d.leads
        (by rcases u₃ with z | z <;> rw [z] <;> nofun) u₄ u₅ fun _ => u₆ ▸ d.notes t'.leads t'.chain), d.rid⟩

end RobustTools.Proof.Batch.Turns
