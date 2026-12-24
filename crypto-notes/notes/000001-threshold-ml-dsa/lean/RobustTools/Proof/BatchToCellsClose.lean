import RobustTools.Proof.BatchToCellsSpoil
/-! The completion of a check and an opening keep what holds of the box. At a spoil the tests of the name are those of the draw. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open Cells (Agree Local)
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {T T₀ : Tape G} {v : G.View} {L : G.Live}
  {B : Bx G} {sim : E.Sim} {real : G.Real} {aux : Aux G} {tb : Tb₁ E} {rid : G.Dg} {P : G.Program} {i j : G.H} {n : ℕ} {V : Set G.View}
  {α : Type} {x : Hy E} {s : LowB E} {y : G.Request} {u : Course G}

theorem message_req {q : G.Request} (e : q.prog = L.req.prog) (t j y z) : Live.message { L with req := q } t j y z = L.message t j y z := by
  obtain ⟨⟨P, a, b⟩, _⟩ := L
  obtain ⟨P', a', b'⟩ := q
  obtain rfl : P' = P := e
  rfl
theorem runOn_some (e : runOn real rid j = some L) : (∃ n, living (real.runs j n) = some L) ∧ L.view.rid = rid := by
  unfold runOn at e
  split_ifs at e with c
  exact Option.some.inj e ▸ c.choose_spec
theorem mem_track {r} (hr : r ∈ ends X M (upM (.track P rid)) s) :
    r = (if AllIn (mirrors s.1.1) P rid then some (trackOf s.1.1 P rid) else none, s) := by
  rw [ends, below_pure (c := .track P rid) rfl, PMF.mem_support_pure_iff] at hr
  exact hr

variable (fine : Fine E X M)
include fine

/-- The test of the draw is the test that the reads have set. -/
theorem gives_iff (h : Pre X M T₀ V sim ((real, aux), (T, tb), B)) (a : AllIn (mirrors real) y.prog rid) (w : sim.world rid = none) (t : G.Table) :
    Gives X y rid (trackOf real y.prog rid) (carOf real y.prog rid) (fun j => (runOn real rid j).map (·.priv)) sim
      (t.mix (sim.base.table y.prog)) ↔ B.log rid t := by
  have l := h.kept.logs rid w (noPass_of fine h.sane a)
  have key {j n L} (e : living (real.runs j n) = some L) (q : L.view.rid = rid) (v z) :
      (rebuilt (trackOf real y.prog rid) (carOf real y.prog rid) j ⟨y, v, 0, fun _ => none⟩ L.priv).message (t.mix (sim.base.table y.prog)) j E.entry z =
        Live.message { bare L with view := v } (t.mix (sim.base.table (bare L).req.prog)) j E.entry z := by
    obtain ⟨p, c, d⟩ := (h.sane.behind fine.ok fine.profile a).2 j n L e q
    have las := h.kept.las.2 j n L e
    rw [show (bare L).req.prog = y.prog from p, ← message_req (L := { bare L with view := v }) (q := y) p.symm]
    congr 1
    simp only [rebuilt, bare, c, d, las]
  rw [l.log]
  refine and_congr ⟨fun k j v z m C b c ⟨n, L, e, f⟩ g => ?_, fun k j v z m x b c d => ?_⟩ (forall₂_congr fun v ok => ?_)
  · subst f
    have := h.sane.runOn fine.profile e
    rw [show L.view.rid = rid from g] at this
    rw [← key e g]
    exact k j v z m _ b c (congrArg (Option.map (·.priv)) this)
  · obtain ⟨L, e, rfl⟩ := Option.map_eq_some_iff.1 d
    obtain ⟨⟨n, e⟩, q⟩ := runOn_some e
    rw [key e q]
    exact k j v z m _ b c ⟨n, L, e, rfl⟩ q
  · refine ⟨fun k P f b c => ?_, fun k b => ?_⟩
    · obtain ⟨rfl, d⟩ := c.eq fine.profile h.sane a
      obtain rfl := h.kept.verdicts _ _ _ b
      rw [d, k b]
      exact forall₂_congr fun _ _ => funext_iff
    · obtain ⟨f, c⟩ := full_of a
      rw [k _ f b c, (c.eq fine.profile h.sane a).2]
      exact forall₂_congr fun _ _ => funext_iff.symm

theorem pre_spoils (h : Pre X M T₀ V sim s) (a : AllIn (mirrors s.1.1) y.prog rid) {r}
    (hr : r ∈ ends X M (spoilsH X M upM (redrawB · rid) y rid (trackOf s.1.1 y.prog rid) sim) s) :
    Pre X M T₀ V r.1.1 r.2 ∧ r.1.1.world rid ≠ none := by
  obtain ⟨⟨real, aux⟩, ⟨T, tb⟩, B⟩ := s
  unfold spoilsH at hr
  split_ifs at hr with w
  · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨h, w⟩
  replace w := not_not.1 w
  rw [ends, lawWith_seq, below_up] at hr
  simp only [plusB, if_pos (show ¬ aux.spoiled rid ∧ AllIn (mirrors real) y.prog rid from ⟨fun c => h.kept.cur rid (.inr c) w, a⟩), lawWith_map, boxD, lawWith_call, deep, Lock.beside, Cells.box,
    PMF.pure_map, PMF.pure_bind] at hr
  rw [redrawB, bind_map_left, mem_lawWith_seq] at hr
  obtain ⟨o, ho, hr'⟩ := hr
  rw [below_box, Cells.box, PMF.map_comp, PMF.mem_support_map_iff] at ho
  obtain ⟨u, -, rfl⟩ := ho
  obtain rfl := mem_lawWith_pure.1 hr'
  have k := h.kept
  obtain ⟨j₀, hj⟩ := a.1
  obtain ⟨_, L₀, e₀, -, q₀⟩ := AllIn.run (s := (real, T₀)) a hj
  obtain ⟨_, -, -, -, -, -, kn⟩ := h.sane.run e₀
  have rd := reads_one (E := E) (k := .rest) (S := {rid}) (φ := fun t => ((plugR real t).table y.prog).src rid)
    (fun a b e => (agree_at (cellwise_real real _ _ _ _ e) rfl).1) B rid
  have fr := k.reads h.sane.tidy rd (q₀ ▸ (h.sane.namedL e₀).named.first)
  have more {n} (c : sim.world n ≠ none) (b) : update sim.world rid (some b) n ≠ none := by
    by_cases q : n = rid
    · rw [q, update_self]; nofun
    · rwa [update_of_ne q]
  refine ⟨⟨h.grows, h.sane, ⟨fun f => f.elim fr.1 fun f => f.elim (fun c => k.cur rid (.inl c) w) fun c => c fun t => ?_,
    fr.2, fun j n L e => ?_, k.verdicts, fun n c => ?_, k.known, k.las, fun n c d => ?_⟩, h.copies, h.named⟩, by simp⟩
  · rw [rd.log]
    beta_reduce
    rw [gives_iff fine h a w t, and_comm, table_eq (real := real) k.known kn y.prog t]
  · dsimp only at e ⊢
    cases q : sim.runs j n with
    | some L' =>
      rw [q] at e
      obtain rfl : L' = L := Option.some.inj e
      exact ⟨(k.lives j n L' q).1, more (k.lives j n L' q).2 _⟩
    | none =>
      simp only [q, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.bind_eq_some_iff] at e
      obtain ⟨c, hc, e⟩ := e
      split_ifs at e with b
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨L₀, e₀, rfl⟩ := copied_mirror.1 (h.copies ▸ hc : c ∈ copied (mirrors real j n))
      have nl := h.sane.namedL e₀
      exact ⟨nl, by rw [show (rebuilt _ _ j (copy L₀) p).view.rid = rid from b, update_self]; nofun⟩
  · by_cases q : n = rid
    · rw [q]; simp
    · exact more (k.cur n (c.imp (fun c => by simpa [Cells.Box.opens, Cells.Box.read, update_of_ne q] using c) fun c => c.resolve_right q)) _
  · have q : n ≠ rid := by rintro rfl; simp at c
    have l := k.logs n (by simpa [update_of_ne q] using c) d
    exact l.frame (fun _ c _ => c) (fun _ c _ => c) rfl rfl (fun _ _ _ => .rfl) fun t => iff_of_eq (congrFun (rd.other _ q) t)

theorem pre_probe (h : Pre X M T₀ V sim s) (hv : v ∈ V) (w : sim.world v.rid = none) (no : sim.verdict v.rid = none)
    (wh : Whole sim.base.runs i P v) {r} (hr : r ∈ ends X M (upM (.probe i P v)) s) :
    Pre X M T₀ V { sim with verdict := update sim.verdict v.rid (some (v, r.1)) } r.2 ∧ r.2.1.1 = s.1.1 := by
  obtain ⟨⟨real, aux⟩, ⟨T, tb⟩, B⟩ := s
  have k := h.kept
  rw [h.copies] at wh
  have live {j} : (∃ n c, mirrors real j n = .live c ∧ c.view = v) → ∃ n L, real.runs j n = .live L ∧ L.view = v := fun ⟨n, c, a, b⟩ => by
    obtain ⟨L, e, rfl⟩ := of_live a
    exact ⟨n, L, e, b⟩
  have ripe : Ripe real aux i P v := ⟨fun c => k.cur _ (.inr c) w, wh.1, live wh.2.1, wh.2.2.1, fun j hj => live (wh.2.2.2 j hj)⟩
  rw [ends, below_up] at hr
  simp only [plusB, if_pos ripe, lawWith_map, boxD, lawWith_call, deep, Lock.beside, Cells.box, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  have rd := reads_one (E := E) (k := .prop) (S := {v.rid}) (φ := fun t => Zero X P v (carOf real P v.rid) ((plugR real t).table P))
    (fun a b e => by simp only [Zero, values_local P _ (cellwise_real real _ _ _ _ e)]) B v.rid
  have fr := k.reads h.sane.tidy rd (h.named v hv).first
  refine ⟨⟨h.grows, h.sane, { k with fair := fr.1, owned := fr.2, verdicts := fun n v' ok e => ?_, logs := fun n c d => ?_ }, h.copies, h.named⟩, rfl⟩
  · dsimp only at e
    by_cases q : n = v.rid
    · rw [q, update_self] at e; cases e; exact q.symm
    · exact k.verdicts n v' ok (by rwa [update_of_ne q] at e)
  · have l := k.logs n c d
    by_cases q : n = v.rid
    · subst q
      obtain ⟨f, full⟩ := full_of wh.1
      obtain ⟨j, hj⟩ := wh.1.1
      obtain ⟨m, L, e, -⟩ := AllIn.run (s := (real, T₀)) wh.1 hj
      obtain ⟨_, -, -, -, -, -, kn⟩ := h.sane.run e
      refine ⟨l.said, fun _ => ⟨P, f, full⟩, fun t => ?_⟩
      rw [rd.log, l.log]
      beta_reduce
      rw [table_eq (real := real) k.known kn P t]
      simp only [Says, no, update_self, reduceCtorEq, false_imp_iff, implies_true, and_true]
      refine and_congr_right fun _ => ⟨fun a v' ok P' f' b c => ?_, fun a => ?_⟩
      · cases b
        obtain ⟨rfl, d⟩ := c.eq fine.profile h.sane wh.1
        rw [d, a]
      · rw [← (full.eq fine.profile h.sane wh.1).2] at *
        exact propext (a _ _ P f rfl full).symm
    · exact l.frame (fun _ c _ => c) (fun _ c _ => c) (update_of_ne q _ _) rfl (fun _ _ _ => .rfl) fun t => by rw [rd.other _ q]

theorem pre_closes (h : Pre X M T₀ V sim s) (hv : u.view ∈ V) {r} (hr : r ∈ ends X M (closesB X M i u sim) s) (odd : ¬ r.1.2.2) :
    Pre X M T₀ V r.1.2.1 r.2 := by
  have al := (h.named _ hv).first
  unfold closesB at hr
  dsimp only at hr
  split_ifs at hr with w
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    exact h.delta al hz
  obtain ⟨t, ht, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_track ht
  split_ifs at hr with a
  · obtain ⟨o, ho, hr'⟩ := mem_lawWith_seq.1 hr
    have pre (c : ¬ (sim.verdict u.view.rid ≠ none ∨ ¬ Whole sim.base.runs i u.req.prog u.view)) :=
      pre_probe fine h hv (not_not.1 w) (not_not.1 fun d => c (.inl d)) (not_not.1 fun d => c (.inr d)) ho
    split_ifs at hr'
    · obtain rfl := mem_lawWith_pure.1 hr'
      exact (pre odd).1
    · obtain ⟨z, hz, hr''⟩ := mem_lawWith_seq.1 hr'
      obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hr''
      obtain ⟨p, e⟩ := pre fun c => odd (.inl c)
      rw [← e] at a hz
      exact (pre_spoils fine p a hz).1.delta al hd
  · obtain rfl := mem_lawWith_pure.1 hr
    exact (odd trivial).elim

theorem good_entry (h : Good X M V x s) (hv : u.view ∈ V) {m c r} (hr : r ∈ ends X M (((coreB X M).core X).entry m i n c u x) s)
    (ok : ¬ r.1.2.bad) : Good X M V r.1.2 r.2 := by
  obtain ⟨T₀, h⟩ := h
  simp only [GoalCore.core, coreB] at hr
  obtain ⟨z, hz, hr'⟩ := mem_lawWith_seq.1 hr
  obtain ⟨d, hd, hr''⟩ := mem_lawWith_seq.1 hr'
  obtain rfl := mem_lawWith_pure.1 hr''
  rw [(mem_lawWith_sample.1 hd).2]
  obtain ⟨y, hy, odd, -, k⟩ := done_ends hz ok
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  refine k V (Pre.after (T₀ := T₀) ?_)
  split_ifs at hw
  · exact pre_closes fine h hv (r := w) hw fun c => odd (.inl c)
  · obtain rfl := mem_lawWith_pure.1 hw
    exact h

theorem good_shows (h : Good X M V x s) (hv : u.view ∈ V) {m r} (hr : r ∈ ends X M (((coreB X M).core X).shows m i n u x) s)
    (ok : ¬ r.1.2.bad) : Good X M V r.1.2 r.2 := by
  obtain ⟨T₀, h⟩ := h
  have al := (h.named _ hv).first
  simp only [GoalCore.core, coreB] at hr
  obtain ⟨y, hy, odd, -, k⟩ := done_ends hr ok
  obtain ⟨a, ha, h₁⟩ := mem_lawWith_seq.1 hy
  obtain ⟨b, hb, h₂⟩ := mem_lawWith_seq.1 h₁
  obtain ⟨c, hc, h₃⟩ := mem_lawWith_seq.1 h₂
  obtain ⟨d, hd, h₄⟩ := mem_lawWith_seq.1 h₃
  obtain rfl := mem_lawWith_pure.1 h₄
  simp only [shownH, not_or, not_not] at odd
  have p₁ : Pre X M T₀ V a.1.1 a.2 ∧ a.1.1.world u.view.rid ≠ none := by
    obtain ⟨t, ht, ha'⟩ := mem_lawWith_seq.1 ha
    obtain rfl := mem_track ht
    split_ifs at ha' with q
    · exact pre_spoils fine h q ha'
    · obtain rfl := mem_lawWith_pure.1 ha'
      exact ⟨h, odd.1⟩
  have p₂ : Pre X M T₀ V a.1.1 b.2 := by
    rcases q : a.1.1.verdict u.view.rid with _ | ⟨v, o⟩ <;> rw [q] at hb
    · obtain rfl := mem_lawWith_pure.1 hb; exact p₁.1
    · exact p₁.1.delta (v := v) (by rw [p₁.1.kept.verdicts _ _ _ q]; exact al) hb
  rw [(mem_lawWith_sample.1 hc).2] at hd
  have p₃ : Pre X M T₀ V a.1.1 d.2 := by
    rcases q : a.1.1.runs i n with _ | L <;> rw [q] at hd
    · obtain rfl := mem_lawWith_pure.1 hd; exact p₂
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hd
      obtain ⟨L', e, -, f⟩ := odd.2.1.2 p₁.2
      obtain rfl : L = L' := Option.some.inj (q.symm.trans e)
      refine p₂.read (k := .opened) (fun t t' g => ?_) (f ▸ al) (.inl p₁.2) hz
      obtain ⟨g₁, g₂, -⟩ := agree_at (cellwise_tableB a.1.1 u.req.prog u.view.rid _ _ _ g) rfl
      simp only [opened, g₁, g₂]
  refine k V (Pre.after (T₀ := T₀) ⟨p₃.grows, p₃.sane, ?_, p₃.copies, p₃.named⟩)
  exact { p₃.kept with logs := fun rid a b => ⟨(p₃.kept.logs rid a b).said, (p₃.kept.logs rid a b).verdict, (p₃.kept.logs rid a b).log⟩ }

end RobustTools.Proof.Batch.Boxed
