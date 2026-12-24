import ExactSeeds.SlotBatch.Proof.Prep.RealPlay
/-! # The verdict on a page -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Dealing B} {K : Link G Δ} {X : G.Profile} {L : Reading G N} {A : Mat}
  {M : G.Program → G.Matching} {t : St K} {rid : G.Dg} {y : Page K} {R : G.Record} {book : G.Dg → Option (Page K)} {b : G.Func}
theorem showing_eq {P : G.Program} (hp : Tame P) (j e got) : P.showing j e got = P.pub e := funext fun p => by
  have := hp.roles p
  unfold Setting.Program.showing
  split
  next c => rw [c] at this; exact this.elim
  next c => rw [c] at this; exact this.elim
  rfl
theorem Inv.over (h : Inv X L A t) (i n) : Moves X L A t { t.s with stand := Setting.put t.s.stand i n .over } :=
  h.keep rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) h.salt h.made h.store
    (fun _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (h.joining _ _ _))
    (fun _ _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (h.going _ _ _ _)) h.went
variable (g : Given X M K L A) (h : At X L A t book b rid y R)
include g h
theorem judge_fail (s : Settled L A t.s rid y) {i n r o} (hs : t.s.stand i n = .going rid r)
    (real : ∀ hid ∈ (Subgaussian.pi (t.coord L A)).support, adversary M (.judge i n o) (t.dress hid) =
      pure ((), { t.dress hid with stand := Setting.put t.s.stand i n .over }))
    (sim : adversary M (.judge i n o) (mix b (update book rid (some y))) =
      pure ((), { mix b (update book rid (some y)) with stand := Setting.put b.stand i n .over })) :
    Fits X L A M t (.judge i n o) (played K L A M b (.judge i n o) book rid y) := fun F F' hF T => by
  have mv := h.inv.over i n
  rw [played, play_pure sim, pure_bind]
  simp only [verdict, Setting.put, update_self, h.mixed.1, Option.getD_some, h.drawn]
  rw [mean_call_pure (a := ((), { t.s with stand := Setting.put t.s.stand i n .over }, t.v)) _ _ _ (by simp only [preparing, hs])]
  refine Eq.trans ?_ (tail_step (t := t.side _) g hF T _ mv.1 (mv.2.2.1 _ h.rest) h.book h.record h.known s.cases.1
    fun u v => ⟨(s.cases.2 u).1, (s.cases.2 u).2 v⟩)
  exact mean_congr' mv.2.1 fun hid hh => by rw [real hid hh, mean_lawWith_pure]; rfl
/-- A pass on a batch that has gone on. -/
theorem judge_pass (d : y.drawn = true) (m : y.mended = false) (ties : Ties (y.note K L A t.s rid)) {i n r x x' d' e got z}
    (hs : t.s.stand i n = .going rid r) (px : R.priv i = some x) (ok : y.R.Allows (pick y.a (t.s.streams y.R.req.prog rid)) x' e)
    (one : R.first.elim (t.s.made d' = none) fun a => a.1 = d') {F F'} (hF : Agree (K := K) X L A F F') (T) :
    t.mean L A (fun s => mean (lawWith G.oracle.answer (adversary M (.judge i n (some (d', e, got, z))) s) T) fun r =>
      F (r.1.1, r.1.2, r.2)) = mean (lawWith (below' M L A Δ) (call (R := Ask.Ans) (.judge i n
        (some (d', y.R.req.prog.showing i (y.R.run (pick y.a (t.s.streams y.R.req.prog rid)) x') got, z))) >>= fun _ =>
          tail K L A b book rid () { y with R := { y.R with first := some (d', (y.R.first.map (·.2)).getD z) } }) ((t.s, t.v), T)) fun r =>
      F' (r.1.1, r.1.2, r.2) := by
  have r := h.inv.record rid R h.record
  have p := h.ok
  obtain ⟨hp, -⟩ := p.req ▸ r.plain g
  obtain ⟨late, hv, ξ, κ, v, fr, cut⟩ := p.passed d m
  replace late := y.R.req.prog.depth_le_span.trans late
  obtain ⟨ξ', κ', fk⟩ := p.fake
  let τ := pick (t.γ rid) (t.s.streams y.R.req.prog rid)
  have kn : known ((truly y.R R τ).hand τ).t = known (t.s.streams y.R.req.prog rid) := known_pick ..
  have kn' : known (y.R.hand (pick y.a (t.s.streams y.R.req.prog rid))).t = known (t.s.streams y.R.req.prog rid) := known_pick ..
  have fake := (hp.values _ (y.R.privs x') y.R.named y.R.stage y.ε ξ' κ' y.o fk.1 fk.2.1 (gives_of g.sound fk.2.2)).2.2 late
  have real := (hp.values _ ((truly y.R R τ).privs x) y.R.named y.R.stage y.ε ξ κ y.o fr.1 fr.2.1 (gives_of g.sound fr.2.2)).2.2 late
  rw [kn'] at fake
  rw [kn] at real
  have exact := (fake.1.1 ok.2.2.2.2.2.2.1).2
  let value := L.wire R.req.prog ((held A hv).cut B (L.req R.req.prog) (y.note K L A t.s rid).Gives)
  have val {k o u} (c : R.req.prog.out k o = some u) :
      value k o = y.R.req.prog.wire u.wire none ((truly y.R R τ).hand τ) ((truly y.R R τ).run τ x) := by
    refine Eq.trans ?_ ((real.2 ties exact).2 k o u (p.req ▸ c)).symm
    simp only [value, ← p.req]
    exact congrArg (L.wire _ · k o) cut
  let y₁ := (R.first.map (·.2)).getD z
  let R' : G.Record := { R with first := some (d', y₁) }
  let y' : Page K := { y with R := { y.R with first := some (d', (y.R.first.map (·.2)).getD z) } }
  let out : G.Result := ⟨d', y.R.req.prog.showing i (y.R.run (pick y.a (t.s.streams y.R.req.prog rid)) x') got, fun k o =>
    (R.req.prog.out k o).map fun u => ⟨u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩,
      (G.kind k).pts.fill ((G.kind k).slot u.wire.slot) G.plus.1 (value k o) (y₁ k o) i, none⟩⟩
  let outs (k o) := (R.req.prog.out k o).map fun u => (u.tag.map fun a => (⟨rid, a, u.wire.slot, u.knows⟩ : G.Address), value k o)
  let s₂ : G.Func := { t.s.note rid R' with
    stand := Setting.put t.s.stand i n (.passed out), made := update t.s.made d' (some outs)
    holds := fun j g' => t.s.holds j g' ∨ (j = i ∧ g' = d') }
  let t₁ : St K := ⟨update t.book rid (some y'), t.s.note rid R', t.v, t.γ⟩
  have i₁ : Inv X L A t₁ := by
    refine h.inv.at rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) p.joined ⟨r.known, r.parse, r.car, r.las, r.terms, r.own, r.stage,
      fun a => by simp [t₁] at a, fun w a => ?_⟩
    obtain rfl := Option.some.inj ((update_self rid _ t.book).symm.trans a)
    exact ⟨p.x, p.req, by simp only [y', R', y₁, p.first], p.las, p.joined, p.opened, p.fake, ⟨p.kept.terms, p.kept.own⟩, p.priv,
      fun a => by simp [y', d] at a, p.live, p.passed, fun a => by simp [y', m] at a⟩
  have mv := i₁.keep (s := s₂) rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) h.inv.salt (fun q w k o a c u₁ u₂ => by
      by_cases q' : q = d'
      · obtain rfl := Option.some.inj ((update_self d' _ t.s.made).symm.trans (q' ▸ u₁))
        obtain ⟨u, hu, c'⟩ := Option.map_eq_some_iff.1 u₂
        rw [← (Prod.mk.inj c').2, val hu]
        exact wire_mem _ fr.1 _
      · exact h.inv.made q w k o a c ((update_of_ne q' ..).symm.trans u₁) u₂) h.inv.store
    (fun _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (h.inv.joining _ _ _))
    (fun _ _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (i₁.going _ _ _ _)) h.inv.went
  have co : t₁.coord L A = t.coord L A := funext fun n => by
    by_cases c : n = rid
    · simp only [St.coord, t₁, y', c, Setting.Func.note, update_self, h.page, h.record, d, if_true]
    · exact coord_other (t' := t₁) rfl rfl (fun _ _ => rfl) c
  rw [mean_call_pure (a := ((), s₂, t.v)) _ _ _ (by
    simp only [preparing, hs, h.record, v]
    rw [if_pos ⟨p.live m, by rw [showing_eq (tame hp.plain), ← p.req]; exact (fake.2 ties exact).1.symm, one⟩])]
  refine Eq.trans ?_ (tail_step (t := t₁.side s₂) (R := R') g hF T _ mv.1 (mv.2.2.1 _ fun n w c =>
    rests_set h.rest (t' := t₁) rfl rfl n w (by simpa using c)) (by simp only [St.side, t₁, h.book, update_idem]; rfl)
    (update_self rid _ t.s.records) h.known (fun a => by simp [m] at a) fun _ _ => ⟨ties, nofun⟩)
  refine mean_congr' (mv.2.1.trans co) fun hid hh => ?_
  have al := page_alike g h.inv h.page h.record (.inr ties) hh
  have dr := h.dressed hid
  rw [(page_from g h.inv h.page h.record hh).1 d] at al dr
  have st (σ) : (t.dress hid).streams (truly y.R R σ).req.prog rid = τ := dr.2 _
  simp only [adversary, show (t.dress hid).stand i n = .going rid _ from hs, dr.1, st,
    show (truly y.R R (pick (t.γ rid) (t.s.streams y.R.req.prog rid))).priv i = some x from px, mean_lawWith_pure]
  rw [if_pos ⟨(allows_iff p.kept al x x' e hp.plain).2 ok, p.first ▸ one⟩, mv.2.2.2]
  have e₁ : (truly y.R R τ).outputs τ x rid = outs := funext fun k => funext fun o => by
    simp only [Setting.Record.outputs, outs, show (truly y.R R τ).req = R.req from p.req]
    cases c : R.req.prog.out k o
    · rfl
    · simp only [Option.map_some, val c, p.req]
  have e₂ : (truly y.R R τ).result τ x rid i d' got y₁ = out := by
    simp only [Setting.Record.result, out, show (truly y.R R τ).req = y.R.req from rfl, showing_eq (tame hp.plain)]
    congr 1
    · exact al.pub ..
    · funext k o
      rw [p.req]
      cases c : R.req.prog.out k o
      · rfl
      · simp only [Option.map_some, val c, p.req, (p.req ▸ hp.plain).outputs _ _ _ c, notMem_empty, if_false]
  have e₃ : (truly y.R R τ).first = R.first := p.first
  rw [e₁, e₃, e₂]
  refine congrArg (fun r => F ((), ({ s₂ with hid := hid, records := r } : G.Func), T)) (funext fun n => ?_)
  by_cases c : n = rid
  · subst c
    simp only [Setting.Func.note, update_self, t₁, St.dress, Option.elim, Option.map_some, y', p.first,
      (page_from g h.inv h.page h.record hh).1 d]
    rfl
  · simp only [Setting.Func.note, update_of_ne c, t₁, s₂, St.dress]
    cases t.book n <;> rfl
theorem fits_judge (s : Settled L A t.s rid y) {i n r} (o) (hs : t.s.stand i n = .going rid r) (bs : b.stand i n = .going rid r)
    (bm : ∀ d, b.made d = none ↔ t.s.made d = none) : Fits X L A M t (.judge i n o) (played K L A M b (.judge i n o) book rid y) := by
  have r₁ (hid) : (t.dress hid).stand i n = .going rid r := hs
  have r₂ : (mix b (update book rid (some y))).stand i n = .going rid r := bs
  have p := h.ok
  obtain ⟨hp, -⟩ := p.req ▸ (h.inv.record rid R h.record).plain g
  rcases o with _ | ⟨d', e, got, z⟩
  · exact judge_fail g h s hs (fun hid _ => by simp only [adversary, r₁]; rfl) (by simp only [adversary, r₂]; rfl)
  have pr := p.priv i
  cases px : R.priv i with
  | none =>
    refine judge_fail g h s hs (fun hid _ => ?_) ?_
    · simp only [adversary, r₁, (h.dressed hid).1, show (truly y.R R _).priv i = none from px]; rfl
    · simp only [adversary, r₂, h.mixed.1, show y.R.priv i = none by simpa [px] using pr]; rfl
  | some x =>
    obtain ⟨x', px'⟩ := Option.isSome_iff_exists.1 (pr.symm.trans (by rw [px]; rfl))
    have one : (y.R.first.elim ((mix b (update book rid (some y))).made d' = none) fun a => a.1 = d') ↔
        R.first.elim (t.s.made d' = none) fun a => a.1 = d' := by
      rw [p.first]; cases R.first; exacts [bm d', Iff.rfl]
    by_cases c : y.R.Allows (pick y.a (t.s.streams y.R.req.prog rid)) x' e ∧ R.first.elim (t.s.made d' = none) fun a => a.1 = d'
    swap
    · refine judge_fail g h s hs (fun hid hh => ?_) ?_
      · simp only [adversary, r₁, (h.dressed hid).1, (h.dressed hid).2, show (truly y.R R _).priv i = some x from px]
        rw [if_neg fun a => c ⟨(allows_iff p.kept (page_alike g h.inv h.page h.record s.alike hh) x x' e hp.plain).1 a.1,
          p.first ▸ a.2⟩]; rfl
      · simp only [adversary, r₂, h.mixed.1, h.mixed.2, px', one, if_neg c]; rfl
    have m : y.mended = false := by
      by_contra u
      obtain ⟨ξ, κ, fk⟩ := p.fake
      have := (hp.values _ (y.R.privs x') y.R.named y.R.stage y.ε ξ κ y.o fk.1 fk.2.1 (gives_of g.sound fk.2.2)).2.2
        (y.R.req.prog.depth_le_span.trans c.1.2.1)
      rw [show known (y.R.hand (pick y.a (t.s.streams y.R.req.prog rid))).t = known (t.s.streams y.R.req.prog rid) from
        known_pick ..] at this
      exact (s.cases.1 (by simpa using u)).elim c.1.1 fun a => a (this.1.1 c.1.2.2.2.2.2.2.1).1
    have ties := (s.cases.2 m).1
    intro F F' hF T
    rw [played, play_pure (a := ((), _)) rfl, pure_bind]
    simp only [r₂, h.mixed.1, h.mixed.2, px', one, if_pos c, verdict, Setting.put, update_self, Setting.Func.note, Option.getD_some,
      Setting.Record.result, bind_assoc, Option.isSome_some, Bool.or_true]
    cases d : y.drawn
    · rw [if_neg nofun]
      refine step_draw g h.inv h.page h.record d h.known _ T _ _ ties c.1.2.1 fun t' i' s' bk => ?_
      exact judge_pass g (book := book) (y := { y with drawn := true }) ⟨i', fun n w a => rests_set h.rest bk (s'.trans (note_self h.record).symm) n w
        (by simpa using a), by rw [bk, h.book, update_idem], s' ▸ h.record, s' ▸ h.known⟩ rfl m (s' ▸ ties) (s' ▸ hs) px
        (s' ▸ c.1) (s' ▸ c.2) hF T |>.trans (by rw [s'])
    · rw [if_pos rfl, pure_bind]
      have := judge_pass (got := got) (z := z) g h d m ties hs px c.1 c.2 hF T
      rwa [d] at this
end ExactSeeds.SlotBatch.Prep.Proof.Sim
