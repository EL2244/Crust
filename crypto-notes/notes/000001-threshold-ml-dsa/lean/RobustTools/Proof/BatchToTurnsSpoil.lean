import RobustTools.Proof.BatchToTurnsCore
/-! Spoils, openings and the other acts of the core come in turn. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}
  {c : Runs G} {s : Hy E} {h : E.Sim} {R : G.Real} {a : Aux G} {T T₀ : Tape G} {tb : Tb₁ E} {i : G.H} {n : ℕ} {u : Course G} {α : Type}

def privsOf (R : G.Real) (rid : G.Dg) : G.H → Option G.Priv := fun j => (runOn R rid j).map (·.priv)
def spoilt (h : E.Sim) (R : G.Real) (P : G.Program) (rid : G.Dg) (t : G.Table) : E.Sim := { h with
  world := update h.world rid (some (t, carOf R P rid, trackOf R P rid))
  runs := fun j n => h.runs j n <|> (copied (h.base.runs j n)).bind fun c =>
    if c.view.rid = rid then (privsOf R rid j).map (rebuilt (trackOf R P rid) (carOf R P rid) j c) else none }
def marked (a : Aux G) (rid : G.Dg) : Aux G := { a with spoiled := fun n => a.spoiled n ∨ n = rid }

theorem Link.good (k : Link E X M c h R a T) (g : G.View → Prop) (v : G.Dg → Option (G.View × Prop)) (w : G.Dg → Option E.tallies.Blinds) :
    Link E X M c { h with verdict := v, shown := w } R { a with good := g } T :=
  ⟨k.sane, k.copies, k.known, k.spoiled, k.store, k.las, fun _ _ _ e => (k.tied _ _ _ e).congr (.refl _) rfl rfl rfl, k.idle, k.all, k.said⟩
theorem Link.seen (k : Link E X M c h R a T) {T' : Tape G} (sane : Sane X M (R, T')) (g : Grows T.tab T'.tab) : Link E X M c (seen h R) R a T' :=
  k.stay sane g rfl rfl (fun _ _ => rfl) rfl k.known rfl rfl rfl

theorem Link.spoil (f : Fine E X M) (k : Link E X M c h R a T) (e : c i n = some u) (w : h.world u.view.rid = none)
    (unready : ∀ l n' u', c l n' = some u' → u'.view.rid = u.view.rid → u'.phase ≠ .ready)
    (all : ∀ l ∈ honest u.req.prog, ∃ n' u', c l n' = some u' ∧ u'.view.rid = u.view.rid) (t : G.Table) :
    Link E X M c (spoilt h R u.req.prog u.view.rid t) R (marked a u.view.rid) T := by
  have other (j n') (q : ridOf (R.runs j n') ≠ some u.view.rid) : (spoilt h R u.req.prog u.view.rid t).runs j n' = h.runs j n' := by
    simp only [spoilt, k.copies]
    rcases z : copied (mirrors R j n') with _ | d
    · simp
    · obtain ⟨L, l, rfl⟩ := copied_mirror.1 z
      rw [Option.bind_some, if_neg (show ¬ (copy L).view.rid = u.view.rid from fun y => q ((ridOf_living l).trans (congrArg some y)))]
      simp
  refine ⟨k.sane, k.copies, k.known, fun r => ?_, k.store, k.las, fun j n' u' e' => ?_, fun j n' e' => ?_, fun r q => ?_, k.said⟩
  · by_cases q : r = u.view.rid
    · simp [marked, spoilt, q]
    · simp [marked, spoilt, q, k.spoiled]
  · have t' := k.tied _ _ _ e'
    by_cases q : u'.view.rid = u.view.rid
    · have p := unready _ _ _ e' q
      obtain ⟨L, l₁, l₂, l₃⟩ := t'.base p
      have w' : (spoilt h R u.req.prog u.view.rid t).world u'.view.rid ≠ none := by simp [spoilt, q]
      have lv := (l₃ (q ▸ w)).1
      refine ⟨t'.name, t'.leads, t'.mem, t'.rid, fun _ => ⟨L, l₁, l₂, fun z => absurd z w'⟩, fun z => absurd z w',
        fun _ => ⟨p, rebuilt (trackOf R u.req.prog u.view.rid) (carOf R u.req.prog u.view.rid) j (copy L) L.priv, ?_, l₂, lv⟩,
        t'.zero, t'.live, t'.shut, t'.chain⟩
      have r : runOn R u.view.rid j = some L := q ▸ lv ▸ k.sane.runOn f.profile l₁
      have d : copied (mirrors R j n') = some (copy L) := copied_mirror.2 ⟨L, l₁, rfl⟩
      simp only [spoilt, k.copies, (t'.calm (q ▸ w)).1, d, Option.bind_some, privsOf, r]
      rw [if_pos (by rw [← q, ← lv]; rfl)]
      rfl
    · exact t'.congr (.refl _) rfl (other _ _ fun z => q (Option.some.inj (t'.rid.symm.trans z))) (update_of_ne q _ _)
  · exact ⟨(k.idle _ _ e').1, (other _ _ (by rw [(k.idle _ _ e').1]; nofun)).trans (k.idle _ _ e').2⟩
  · by_cases z : r = u.view.rid
    · exact z ▸ ⟨i, n, u, e, rfl, all⟩
    · exact k.all r (by simpa only [spoilt, update_of_ne z] using q)

/-- The streams of the parties meet the test of a spoil. -/
theorem Link.gives (f : Fine E X M) (k : Link E X M c h R a T) (e : c i n = some u) (p : u.phase ≠ .ready)
    (all : AllIn (mirrors R) u.req.prog u.view.rid)
    (zero : ∀ v ok, h.verdict u.view.rid = some (v, ok) → v.rid = u.view.rid ∧ (ok ↔ Zero X E R u.req.prog v)) :
    Gives X u.req u.view.rid (trackOf R u.req.prog u.view.rid) (carOf R u.req.prog u.view.rid) (privsOf R u.view.rid) h (R.table u.req.prog) := by
  refine ⟨fun j v z m x q r y => ?_, fun v ok q => (zero v ok q).1 ▸ (zero v ok q).2⟩
  obtain ⟨L, l, rfl⟩ := Option.map_eq_some_iff.1 y
  unfold runOn at l
  split_ifs at l with d
  obtain ⟨⟨n', l₁⟩, l₂⟩ := d.choose_spec
  rw [Option.some.inj l] at l₁ l₂
  obtain ⟨L₀, b₁, b₂, -⟩ := (k.tied _ _ _ e).base p
  have req : L.req = u.req := (k.sane.same_req l₁ b₁ (l₂.trans (Option.some.inj ((k.tied _ _ _ e).rid.symm.trans (ridOf_living b₁))))).trans b₂
  have := (k.said j v z m q).2 n' L l₁ (l₂.trans r.symm)
  rw [← k.sane.rebuilt f.ok f.profile all l₁ l₂ (k.las _ _ _ l₁)] at this
  rw [← this, ← req]
  rfl

theorem mem_spoils {y : G.Request} {rid r} (w : h.world rid = none) (free : ¬ a.spoiled rid) (all : AllIn (mirrors R) y.prog rid)
    (known : h.base.known = R.known)
    (kn : R.known.isSome) (hr : r ∈ (lawWith (below X M) (spoilsH X M up₁ drawn y rid (trackOf R y.prog rid) h) (((R, T₀), a), tb)).support) :
    r.2.1 = ((R, T₀), marked a rid) ∧ ∃ t, r.1 = (spoilt h R y.prog rid t, False) ∧
      (Gives X y rid (trackOf R y.prog rid) (carOf R y.prog rid) (privsOf R rid) h (R.table y.prog) →
        Gives X y rid (trackOf R y.prog rid) (carOf R y.prog rid) (privsOf R rid) h t) := by
  rw [spoilsH, if_neg (not_not.2 w)] at hr
  obtain ⟨⟨o, st⟩, ho, hr⟩ := mem_lawWith_seq.1 hr
  have e : plusReal E.entry X M (.spoil y.prog rid) ((R, T₀), a) =
      .pure (some ((R.table y.prog).src rid, carOf R y.prog rid, privsOf R rid), (R, T₀), marked a rid) :=
    congrArg PMF.pure (if_pos ⟨free, all⟩)
  obtain ⟨o₁, o₂⟩ := mem_pure_up e ho
  dsimp only at o₁ o₂
  subst o₁
  dsimp only at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, e'⟩ := mem_lawWith_map.1 hx
  obtain ⟨z₁, z₂⟩ := mem_lawWith_sample.1 hz
  rw [mem_lawWith_pure.1 hr, ← e']
  refine ⟨(congrArg Prod.fst z₂).trans o₂, _, rfl, fun q => ?_⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 kn
  have tab : R.hid.mix (h.base.table y.prog) = R.table y.prog := by
    simp only [Real.table, Setting.Sim.table, known, hd, Option.getD_some]
  refine (given_passes (test := fun u : G.Table => (u.mix (h.base.table y.prog)).src rid = _ ∧
    Gives X y rid _ _ _ h (u.mix (h.base.table y.prog))) (event_ne_zero_iff.2 ⟨R.hid, ?_, by simp⟩) z₁).2
  rw [Set.mem_setOf_eq, tab]
  exact ⟨rfl, q⟩

theorem mem_track {P rid r} (hr : r ∈ (lawWith (below X M) (up₁ (.track P rid)) (((R, T₀), a), tb)).support) :
    r.1 = (if AllIn (mirrors R) P rid then some (trackOf R P rid) else none) ∧ r.2.1 = ((R, T₀), a) := mem_pure_up rfl hr

theorem Link.isSome (k : Link E X M c h R a T) (e : c i n = some u) (p : u.phase ≠ .ready) : R.known.isSome := by
  obtain ⟨L, l, -⟩ := (k.tied _ _ _ e).base p
  obtain ⟨_, -, -, -, -, -, kn⟩ := k.sane.run l
  exact kn

/-! ## Acts that touch no course -/

theorem fix_next (k : Link E X M c s.sim R a T) (g : Grows T.tab T₀.tab) {k₁ k₂ r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ drawn).fix k₁ k₂ s) (((R, T₀), a), tb)).support) (ok : ¬ r.1.flag) :
    (r.1.odd → s.odd) ∧ Link E X M c r.1.sim r.2.1.1.1 r.2.1.2 r.2.1.1.2 ∧ r.2.1.1.1.runs = R.runs ∧
      (R.known.isSome → r.2.1.1.1 = R) ∧ r.1.sim.verdict = s.sim.verdict ∧ r.1.sim.world = s.sim.world ∧ r.1.sim.shown = s.sim.shown := by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨-, z, hz, -, e₂, e₃, sane, e₄⟩ := mem_done hy
  obtain rfl := mem_lawWith_pure.1 hz
  obtain ⟨x₁, x₂, x₃⟩ := mem_fix (mem_up hx)
  have same (kn : R.known.isSome) : x.2.1.1.1 = R := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 kn
    rw [x₁, hd, Option.getD_some, ← hd]
  dsimp only at *
  rw [e₂, e₃, x₃]
  exact ⟨fun z => (e₄.1 z).resolve_right id, k.stay (sane ok) (x₂ ▸ g) (by rw [x₁]) (by rw [x₁]) (fun kn _ => by rw [same kn]) rfl
    (by rw [x₁, ← k.known]; rfl) rfl rfl rfl, by rw [x₁], same, rfl, rfl, rfl⟩

theorem draw_next (k : Link E X M c s.sim R a T) (g : Grows T.tab T₀.tab) {r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ drawn).draw i s) (((R, T₀), a), tb)).support) (ok : ¬ r.1.2.flag) :
    Next X M c s R r.1.2 r.2.1 := by
  obtain ⟨-, x, hx, -, e₂, e₃, sane, e₄⟩ := mem_done hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆⟩ := mem_draw (mem_up hy)
  have back : Back R y.2.1.1.1 := .of_runs y₂ y₃ y₆ y₁
  rw [e₂]
  exact ⟨fun z => (e₄.1 z).resolve_right id, by
    rw [e₃]; dsimp only; rw [y₅]
    exact k.stay (sane ok) (y₄ ▸ g) y₁ y₆ (fun _ => back.table) rfl (k.known.trans y₃.symm) rfl rfl rfl, back, e₃ ▸ rfl, e₃ ▸ rfl, e₃ ▸ rfl⟩

theorem finish_next (f : Fine E X M) (k : Link E X M c s.sim R a T) (g : Grows T.tab T₀.tab) (e : c i n = some u) (p : u.phase = .locked) {r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ drawn).finish i n s) (((R, T₀), a), tb)).support) (ok : ¬ r.1.flag)
    (w : s.sim.world u.view.rid = none) (v : s.sim.verdict u.view.rid = some (u.view, True)) :
    Next X M (put c i n (some { u with phase := .ready })) s R r.1 r.2.1 := by
  have t := k.tied _ _ _ e
  obtain ⟨L, l₁, l₂, l₃⟩ := t.base (by rw [p]; nofun)
  obtain ⟨lv, -, lj⟩ := l₃ w
  replace lj := lj (by rw [p]; exact ⟨nofun, nofun⟩)
  have len := t.shut (.inr (.inl p))
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨-, x, hx, -, e₂, e₃, sane, e₄⟩ := mem_done hy
  simp only [k.copies, mirrors, lj, mirror, copy, lv, w, v, and_self, if_true] at hx
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hx
  obtain ⟨z₁, z₂, z₃⟩ := mem_finish lj (l₂ ▸ lv ▸ len) (fun q => by
    have := (k.shape f e).2.2.2.1 q
    rw [l₂, Program.target]
    split
    · exact absurd ⟨_, _, _, ‹_›⟩ this
    · rfl) (mem_up hz)
  dsimp only at *
  have g₃ : Grows T.tab z.2.1.1.2.tab := z₁ ▸ g
  have key : Back R z.2.1.1.1 ∧ (∀ j n', ¬ (j = i ∧ n' = n) → z.2.1.1.1.runs j n' = R.runs j n') ∧
      ridOf (z.2.1.1.1.runs i n) = some u.view.rid := by
    rcases z₃ with z₃ | ⟨out, mem, z₃⟩ <;> rw [z₃]
    · exact ⟨.of_runs rfl rfl rfl rfl, fun _ _ _ => rfl, t.rid⟩
    · exact ⟨.put rfl rfl rfl rfl nofun, fun _ _ q => Plain.put_ne _ _ q, by dsimp only; rw [Plain.put_self, lv]; rfl⟩
  rw [e₂]
  refine ⟨fun z => (e₄.1 z).resolve_right (not_not.2 (l₂ ▸ len)), ?_, key.1, e₃ ▸ rfl, e₃ ▸ rfl, e₃ ▸ rfl⟩
  rw [e₃, z₂]
  exact k.move e (sane ok) g₃ key.1 (fun j n' q => ⟨key.2.1 j n' q, rfl⟩) rfl rfl rfl rfl rfl
    ⟨t.name.imp fun _ x => ⟨x.1, g₃ _ _ x.2⟩, t.leads.mono g₃, t.mem, key.2.2, fun z => absurd rfl z, fun _ => ⟨(t.calm w).1, nofun⟩,
      fun z => absurd w z, nofun, nofun, fun _ => len, (t.congr g₃ rfl rfl rfl : Tied E X s.sim R _ i n u).chain⟩ fun _ _ _ _ q => .inl q

/-- A start gives a new course, on a name that is not spoiled and has no verdict. -/
theorem start_next (f : Fine E X M) (k : Link E X M c s.sim R a T) (g : Grows T.tab T₀.tab) {x priv r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ drawn).start i x priv s) (((R, T₀), a), tb)).support) (ok : ¬ r.1.2.flag) :
    match r.1.1 with
    | none => Next X M c s R r.1.2 r.2.1
    | some (n, y, rid) => c i n = none ∧ (r.1.2.odd → s.odd) ∧ (∀ n' u', c i n' = some u' → u'.view.rid ≠ rid) ∧ i ∈ honest y.prog ∧
      (∀ l n' u', c l n' = some u' → u'.view.rid = rid → u'.req = y) ∧
      Link E X M (put c i n (some ⟨y, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩)) r.1.2.sim r.2.1.1.1 r.2.1.2 r.2.1.1.2 ∧
      (r.2.1.1.1.hid = R.hid ∧ r.2.1.1.1.known = R.known ∧ ∃ L : G.Live, L.view.rid = rid ∧ r.2.1.1.1.runs = put R.runs i n (.joining L)) ∧
      r.1.2.sim.verdict = s.sim.verdict ∧ r.1.2.sim.world = s.sim.world ∧ r.1.2.sim.shown = s.sim.shown := by
  obtain ⟨-, z, hz, e₁, e₂, e₃, sane, e₄⟩ := mem_done hr
  obtain ⟨⟨o, st⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
  obtain ⟨g₁, a₁, spec⟩ := mem_start (mem_up hy)
  replace sane := sane ok
  have g₃ := g.trans g₁
  have odd : r.1.2.odd → s.odd := fun z => (e₄.1 z).resolve_right id
  rw [e₁, e₂, e₃]
  rcases o with _ | ⟨n, y, rid⟩ <;> dsimp only at *
  · exact ⟨odd, by rw [e₃, spec, a₁]; exact k.seen (spec ▸ sane) g₃, spec ▸ .of_runs rfl rfl rfl rfl, e₃ ▸ rfl, e₃ ▸ rfl, e₃ ▸ rfl⟩
  obtain ⟨rfl, parse, name, salt, L, rfl, lv, las, r₁⟩ := spec
  have runs : st.1.1.1.runs = put R.runs i (R.count i) (.joining L) := by rw [r₁]
  have new : c i (R.count i) = none := by
    rcases q : c i (R.count i) with _ | w
    · rfl
    · have := (k.tied _ _ _ q).rid
      rw [show R.runs i (R.count i) = .unused from sane_unused k.sane salt] at this
      cases this
  have old {j n' w} (q : c j n' = some w) : st.1.1.1.runs j n' = R.runs j n' := by
    rw [runs, Plain.put_ne _ _ fun z => (by rw [z.1, z.2, new] at q; cases q)]
  have l₁ : living (st.1.1.1.runs i (R.count i)) = some L := by rw [runs, Plain.put_self]; rfl
  have fresh (n' u') (q : c i n' = some u') (z : u'.view.rid = rid) : False := by
    have := sane_one f.profile sane ((congrArg ridOf (old q)).trans (k.tied _ _ _ q).rid) ((ridOf_living l₁).trans (by rw [lv, z]))
    rw [this, new] at q
    cases q
  have req (l n' u') (q : c l n' = some u') (z : u'.view.rid = rid) : u'.req = L.req := by
    obtain ⟨x', p', t'⟩ := (k.tied _ _ _ q).name
    obtain rfl := sane.tidy.name_eq (g₃ _ _ t') (z ▸ name)
    exact Option.some.inj (p'.symm.trans parse)
  obtain ⟨_, -, -, -, hon, tar, -⟩ := sane.run l₁
  have mem : i ∈ honest L.req.prog := mem_sdiff.2 ⟨(f.robust _ _ parse).2.1 ▸ tar, hon⟩
  have w : s.sim.world rid = none := by
    by_contra z
    obtain ⟨l, n', u', q, z, all⟩ := k.all rid z
    obtain ⟨n'', u'', q', z'⟩ := all i (req _ _ _ q z ▸ mem)
    exact fresh _ _ q' z'
  refine ⟨new, odd, fresh, mem, req, ?_, ⟨by rw [r₁], by rw [r₁], L, by rw [lv], runs⟩, rfl, rfl, rfl⟩
  rw [a₁]
  refine ⟨sane, rfl, by rw [r₁]; exact k.known, k.spoiled, by rw [r₁]; exact k.store, fun j n' L' q => ?_, fun j n' u' q => ?_,
    fun j n' q => ?_, fun r q => ?_, fun j v z msg q => ?_⟩
  · rw [runs] at q
    rcases put_cases (rfl : put R.runs i (R.count i) (.joining L) j n' = _) with ⟨-, -, z⟩ | ⟨-, z⟩
    · rw [← z] at q; cases q; rw [las, k.store]; rfl
    · exact k.las j n' L' (z ▸ q)
  · rcases put_cases q with ⟨rfl, rfl, z⟩ | ⟨z, q⟩
    · cases z
      exact ⟨⟨x, parse, name⟩, .base, mem, by rw [ridOf_living l₁, lv], fun _ => ⟨L, l₁, rfl, fun _ => ⟨lv, fun _ => by rw [runs, Plain.put_self],
        fun z => absurd rfl z.1⟩⟩, fun _ => ⟨(k.idle _ _ new).2, nofun⟩, fun z => absurd w z, fun _ => rfl, nofun,
        (by rintro (z | z | z) <;> cases z), fun z => absurd z (by simp [View.len])⟩
    · exact (k.tied _ _ _ q).congr g₃ (old q) rfl rfl
  · rcases put_cases q with ⟨-, -, z⟩ | ⟨z, q⟩
    · cases z
    · rw [runs, Plain.put_ne _ _ z]; exact k.idle _ _ q
  · obtain ⟨l, n', u', b, d, all⟩ := k.all r q
    exact ⟨l, n', u', put_new new b, d, fun l' hl => let ⟨n'', u'', x, y⟩ := all l' hl; ⟨n'', u'', put_new new x, y⟩⟩
  · obtain ⟨⟨n', u', b, d⟩, said⟩ := k.said j v z msg q
    refine ⟨⟨n', u', put_new new b, d⟩, fun n'' L' x' y' => ?_⟩
    rw [runs] at x'
    rcases put_cases (rfl : put R.runs i (R.count i) (.joining L) j n'' = _) with ⟨rfl, -, z⟩ | ⟨-, z⟩
    · rw [← z] at x'; cases x'
      exact (fresh _ _ b (d.trans (y'.symm.trans (by rw [lv])))).elim
    · rw [show st.1.1.1.table L'.req.prog = R.table L'.req.prog by rw [r₁]; rfl]
      exact said n'' L' (z ▸ x') y'

end RobustTools.Proof.Batch.Turns
