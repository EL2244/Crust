import Sylvanite.Proof.Math.Passwords.RaidFreeStep
/-! Whole steps, and the data keys do not show. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par Nm Z Bounded blur)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {C : Ctx ef blank}
  {shape : Bytes → Option Shape} {rates : Rate × Rate} {G : Type} {RG : G → Type}

/-- Cells from a table in the state. -/
noncomputable def cellW (q : EnvQ) (L : Cells) : (ef.model blank).Adv G RG (EnvR q × Cells) := Comp.coin (cellH q L)

theorem runIdeal_eq (c : MA ef blank β) :
    runIdeal ef blank c = runP _ (Prod.fst <$> wrap (cellW (G := Empty) (RG := fun _ => Unit)) c []) := by
  let D := unif (SumR (fun q : (ℕ × Nm) × Z => (fun _ : Z => Block) q.2) fun _ : ℕ => Block)
  rw [runIdeal, runP_eq_runH, runP_eq_runH, runH_map,
    runH_via (hg := fun | .inl q, L => ro D (.inl q.2) L | .inr e, L => ro D (.inr e) L)
      (by rintro (_ | e) m t <;> exact run_call ..),
    runH_wrap (hk := fun q s => (cellH q s.1).map fun o => (o.1, o.2, s.2))
      (by intro q s m t; simp [cellW, PMF.map_comp, Function.comp_def]), PMF.map_comp]
  refine runH_fst_eq (fun L s => (∀ c, Log.get s.1 (.inl c) = Log.get L (.inl c)) ∧
    ∀ c, Log.get s.1 (.inr c) = Log.get L (.inr c)) ?_ c ⟨fun _ => rfl, fun _ => rfl⟩
  rintro (q | e) L s h
  · refine .map_right (ro_lift (D := D) (D' := unif fun _ : CQ => Block) (q := Sum.inl q.2) (q' := .inl q.2) (L := L) (L' := s.1)
      (fun a => a) ((PMF.map_id _).trans (unif_eq ..)) ((h.1 _).trans (Option.map_id_apply).symm)
      (fun _ _ => And.intro rfl h) fun a _ => And.intro rfl ⟨fun c => ?_, fun c => ?_⟩)
    · by_cases e : c = q.2
      · subst e; simp
      · rw [Log.get_cons_ne (by simpa using e), Log.get_cons_ne (by simpa using e), h.1]
    · rw [Log.get_cons_ne (by simp), Log.get_cons_ne (by simp), h.2]
  · refine .map_right (ro_lift (D := D) (D' := unif fun _ : CQ => Block) (q := Sum.inr e) (q' := .inr e) (L := L) (L' := s.1)
      (fun a => a) ((PMF.map_id _).trans (unif_eq ..)) ((h.2 _).trans (Option.map_id_apply).symm)
      (fun _ _ => And.intro rfl h) fun a _ => And.intro rfl ⟨fun c => ?_, fun c => ?_⟩)
    · rw [Log.get_cons_ne (by simp), Log.get_cons_ne (by simp), h.1]
    · by_cases e' : c = e
      · subst e'; simp
      · rw [Log.get_cons_ne (by simpa using e'), Log.get_cons_ne (by simpa using e'), h.2]

theorem run_cellW {ρ} (h : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ G, ρ → PMF (SumR (SumR (ef.model blank).RE (RX O)) RG q × ρ))
    (c : MA ef blank β) (L t) : (wrap cellW c L).run h t =
      (c.run (prodH (fun q => h (.inl q)) cellH) (t, L)).map fun o => ((o.1, o.2.2), o.2.1) := by
  unfold wrap
  induction c generalizing L t with
  | pure a => simp [PMF.pure_map]
  | query q k ih => 
    simp only [alone, cellW, Comp.subst_ask] at ih
    rcases q with q | q <;>
      simp [ih, prodH, alone, cellW, PMF.map_bind, PMF.bind_map, Function.comp_def]
  | sample p k ih => simp [ih, PMF.map_bind]

/-- The context of fixed functions. -/
noncomputable def ctxOf {P : Type} {RP : P → Type} (ω : Fns O RP) (Q : ℕ) : Ctx ef blank where
  ρ := ef.τ
  g q t := ef.stepAt blank ω (.inl q) t
  f s := ω (.inl (.inl s))
  fixed s t := by simp [Effect.stepAt, Effect.lower, PMF.pure_map]
  Q := Q

def ctx0 {P : Type} {RP : P → Type} (ω : Fns O RP) (Q : ℕ) : (ctxOf (ef := ef) (blank := blank) ω Q).ρ := ef.t₀

theorem ev_cellW (ω : Fns O fun _ : Empty => Unit) (Q) (c : MA ef blank β) :
    ef.ev blank ω (Prod.fst <$> wrap cellW c []) = ((ctxOf ω Q).run c (ctx0 ω Q) []).map Prod.fst := by
  rw [Effect.ev, Comp.run_map, run_cellW, PMF.map_comp, PMF.map_comp]; rfl

def fr (π : Par) (d : PW) (x x' : Bytes) (sec : Bool) (idx : List (Bytes × ℕ)) (ks : List Bytes) : Fr :=
  ⟨x, x', ∃ e ∈ d, ¬ Dict π.g' π.p e.1, d = none, sec, idx, sec = false, ks⟩

/-- The frame of a state. -/
def frOf (π : Par) (d : PW) (x x' : Bytes) (sec : Bool) (s s' : GS ef ob blank X) : Fr :=
  fr π d x x' sec s.aux.idx (ksOf s.1 s'.1)

def unsec (s : TS ef ob blank X) : TS ef ob blank X := (s.1, s.2.1, s.2.2.1, { s.2.2.2 with second := false })

def GR (π : Par) (d d' : PW) (x x' : Bytes) (m : ℕ) (s s' : GS ef ob blank X × C.ρ × Cells) : Prop :=
  SR d d' s.1.1 s'.1.1 ∧ RT π (frOf π d x x' false s.1 s'.1) (unsec s.1.2) (unsec s'.1.2) ∧
    s'.1.aux.second = s.1.aux.second ∧ s.2.1 = s'.2.1 ∧ RL (frOf π d x x' false s.1 s'.1) m s.2.2 s'.2.2

theorem RA.reframe {d x x' b i k a a'} (h : RA π (fr π d x x' b i k) a a') (c k') :
    RA π (fr π d x x' c a.idx k') { a with second := c } { a' with second := c } := by
  obtain ⟨_, rfl⟩ := h.eq
  exact ⟨⟨_, rfl⟩, h.x, h.card, h.bad, h.pre, rfl, List.prefix_rfl, fun _ => rfl, h.idx.3, h.idx.4⟩

/-- A guess at the web server was right on the left only: `x` is a candidate on the left, or the left side is spent. -/
def Hit (π : Par) (d d' : PW) (x x' : Bytes) (s s' : GS ef ob blank X) : Prop :=
  x ≠ x' ∧ d.isSome ∧ s.1.pw = d ∧ s'.1.pw = d' ∧ (∃ b i k, RA π (fr π d x x' b i k) s.aux s'.aux) ∧
    (x ∈ s.aux.cand ∨ s.aux.spent)

abbrev AQ (M : Model Bytes H) := (M.E ⊕ Bytes) ⊕ (Op ⊕ Unit)
def wq : AQ M → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)

theorem before_rel {d d' x x' i k u u' f f' a a'} (hu : SR d d' u u')
    (h : RF π (fr π d x x' false i k) (f, { a with second := false }) (f', { a' with second := false })) (q : Op) :
    RA π (fr π d x x' q.second a.idx k) (before shape π true q u f a) (before shape π true q u' f' a') := by
  have re : ∀ {b b' : Aux} (c), RA π (fr π d x x' false i k) { b with second := false } { b' with second := false } →
      b.idx = a.idx → RA π (fr π d x x' c a.idx k) { b with second := c } { b' with second := c } :=
    fun c e e' => e' ▸ e.reframe c k
  have ex : ∀ r t, d.isSome → ∀ c, RA π (fr π d x x' c a.idx k) { exposeAt π true f r t a with second := c }
      { exposeAt π true f' r t a' with second := c } := fun r t hd c => by
    have e : ∀ (f : Uc.Fn) (a : Aux), ({ exposeAt π true f r t a with second := false } : Aux) =
        exposeAt π true f r t { a with second := false } ∧ (exposeAt π true f r t a).idx = a.idx := fun f a => by
      unfold exposeAt; cases f.owner r
      · exact ⟨rfl, rfl⟩
      · dsimp only; rw [apply_ite (fun b : Aux => ({ b with second := false } : Aux)), apply_ite Aux.idx]
        exact ⟨rfl, ite_self _⟩
    refine re c ?_ (e ..).2
    rw [(e ..).1, (e ..).1]
    exact RA.expose (by rintro rfl; cases hd) h r t
  have jb : ∀ j (g : Bool), RA π (fr π d x x' true a.idx k) (before shape π true (if g then .reply j [] else .deliver j ⟨[], 0, false, fun _ => false⟩) u f a)
      (before shape π true (if g then .reply j [] else .deliver j ⟨[], 0, false, fun _ => false⟩) u' f' a') := fun j g => by
    have := rel_join (forall₂_get hu.jobs j)
    cases g <;> simp only [before, if_true, Bool.false_eq_true, if_false, true_and, false_and] <;>
      generalize u.jobs[j]?.join = o at this <;> generalize u'.jobs[j]?.join = o' at this <;>
      rcases this with @⟨⟨_, _, p, kd⟩, ⟨_, _, p', kd'⟩, ⟨⟨-, -, hp, hk⟩, hd⟩⟩ | _ <;> try exact re _ h.2 rfl
    all_goals
      dsimp only at hp hk
      have hr : p'.record = p.record ∧ p'.tag = p.tag := by rw [hp.eq]; exact ⟨rfl, rfl⟩
      rcases hk with _ | @⟨_ | _, _⟩ | _ <;> try exact re _ h.2 rfl
    · dsimp only; rw [hr.1, hr.2]; exact ex _ _ hd _
    · dsimp only
      rw [hr.1, hr.2, show u'.bends shape p.record.kref = u.bends shape p.record.kref by rw [hu.eq]; rfl]
      split
      exacts [re _ h.2.stop rfl, ex _ _ hd _]
  cases q
  case deliver j _ => exact jb j false
  case reply j _ => exact jb j true
  case steal j =>
    have := forall₂_get hu.made j
    simp only [before]
    generalize u.made[j]? = o at this
    generalize u'.made[j]? = o' at this
    rcases this with ⟨⟨e, -⟩, hd⟩ | _
    · simp only [Option.elim]
      rw [e]
      split
      exacts [re _ h.2.stop rfl, ex _ _ hd _]
    · exact re _ h.2 rfl
  all_goals exact re _ h.2 rfl

theorem after_eq (q : Op) (u w : Site ℕ St' ℕ) (s : TS ef ob blank X) : after ef ob blank X π true q u w s =
    if (q.job u).isSome ∧ u.tried < w.tried then (s.1, s.2.1, s.2.2.1, guessAt π true s.2.2.1 (xOf (q.job u)) s.2.2.2) else s := by
  cases q <;> simp only [after, Op.job, Option.isSome_none, Bool.false_eq_true, false_and, if_false] <;>
    split <;> simp [*, xOf]

theorem job_rel {d d' u u'} (hu : SR d d' u u') (q : Op) :
    (q.job u').isSome = (q.job u).isSome ∧ ((q.job u).isSome → d.isSome) := by
  have : ∀ j : ℕ, u'.jobs[j]?.join.isSome = u.jobs[j]?.join.isSome ∧ (u.jobs[j]?.join.isSome → d.isSome) := fun j => by
    have := rel_join (forall₂_get hu.jobs j)
    generalize u.jobs[j]?.join = o at this
    generalize u'.jobs[j]?.join = o' at this
    cases this; exacts [⟨rfl, fun _ => ‹_ ∧ _›.2⟩, ⟨rfl, by simp⟩]
  cases q <;> first | exact this _ | exact ⟨rfl, by simp [Op.job]⟩

theorem guessAt_mem (f x) (a : Aux) : x ∈ (guessAt π true f x a).cand ∨ (guessAt π true f x a).spent := by
  unfold guessAt; dsimp only; split
  · exact .inr rfl
  · exact .inl (by simp [Aux.recount, Aux.cand])
theorem guessAt_idx (f x) (a : Aux) : (guessAt π true f x a).idx = a.idx := by
  unfold guessAt; dsimp only; split <;> rfl

theorem tstep_lift {d d' x x' m} {s s' : GS ef ob blank X × C.ρ × Cells} (h : GR π d d' x x' m s s')
    (hF : x = x' ∨ x'.length ≠ num(digestBytes)) (b b') (q : AQ M)
    (hq : d = none → ∀ D, q ≠ .inr (.inl (.draw D))) (hm : m + wq q ≤ C.Q) :
    Lift (fun o o' => (o.1.1 = o'.1.1 ∧ GR π d d' x x' (m + wq q) (o.1.2, o.2) (o'.1.2, o'.2)) ∨
        Hit π d d' x x' o.1.2 o'.1.2) (wq q * (C.Q / 2 ^ 256))
      (C.run (tstep ef ob blank hard S X ver shape rates π true b q s.1) s.2.1 s.2.2)
      (C.run (tstep ef ob blank hard S X ver shape rates π true b' q s'.1) s'.2.1 s'.2.2) := by
  obtain ⟨⟨u, l, t, f, a⟩, r, L⟩ := s
  obtain ⟨⟨u', _, _, f', a'⟩, _, L'⟩ := s'
  obtain ⟨hu, ⟨⟨⟩, ⟨⟩, hf⟩, hc, ⟨⟩, hL⟩ := h
  simp only [frOf, GS.aux, unsec] at hu hf hL hc
  rcases q with q | q | q
  · simp only [tstep, Ctx.run, Comp.run_map, wq, Sum.elim_inl, Nat.cast_zero, zero_mul]
    have h0 : RF π { fr π d x x' false a.idx (ksOf u u') with sec := a.second } (f, a) (f', a') := by
      obtain ⟨hl, e⟩ := hf.2.eq
      refine ⟨hf.1, ⟨hl, ?_⟩, hf.2.x, hf.2.card, hf.2.bad, hf.2.pre, rfl, hf.2.idx.1, hf.2.idx.2, hf.2.idx.3, hf.2.idx.4⟩
      cases a; cases a'; cases hc; cases e; rfl
    refine .map_iff (((simA_bis _ _ h0).lift C.g cellH r L L').mono ?_ le_rfl)
    rintro ⟨⟨_, _, g, c⟩, _⟩ ⟨⟨_, _, g', c'⟩, _⟩ ⟨⟨e1, e2, e3, e5⟩, e4, rfl, rfl⟩
    have hi : c.idx = a.idx := e5.idx.exact rfl
    obtain ⟨_, e6⟩ := e5.eq
    dsimp only at e6
    subst e6
    refine .inl ⟨e1, ⟨by rw [hu.eq], hu.pw, hu.law, hu.opened, hu.made, hu.jobs⟩, ⟨rfl, e2, e3, ⟨_, rfl⟩, e5.x, e5.card,
      e5.bad, e5.pre, rfl, List.prefix_rfl, fun _ => rfl, e5.idx.3, e5.idx.4⟩, rfl, e4, ?_⟩
    simpa only [frOf, GS.aux, hi, ksOf, add_zero] using hL
  · have hT : Tri hard S X ver π (fr π d x x' q.second a.idx (ksOf u u')) C (C.Q / 2 ^ 256) 1 (stepS shape rates b q u)
        (stepS shape rates b' q u') (Post (fr π d x x' q.second a.idx (ksOf u u')) d d' u u' (xOf (q.job u)) (xOf (q.job u'))) := by
      by_cases e : ∀ D, q ≠ .draw D
      · exact stepS_tri hu b b' q e rfl Iff.rfl hF rfl
      · obtain ⟨D, rfl⟩ : ∃ D, q = .draw D := by simpa using e
        have h1 : u.pw.isSome := by rw [hu.pw]; cases d; exacts [absurd rfl (hq rfl D), rfl]
        have h2 : u'.pw.isSome := by
          have := congrArg Option.isSome hu.law
          rw [hu.eq]; rw [hu.pw] at h1; simpa [h1] using this
        simp only [stepS, Site.step, h1, h2, if_true]
        exact .pure' (Plain.post (o := ((), u)) (o' := ((), u')) ⟨rfl, hu, rfl, rfl, rfl⟩ _ _)
    have hd : ∀ {d₁ : PW} {w : Site ℕ St' ℕ} (s : GS ef ob blank X), w.pw = d₁ → s.1.pw = d₁ →
        drawn ef ob blank X π w s = pure s := fun {d₁ w} s e e' => by
      unfold drawn; rw [e, e']; cases d₁ <;> rfl
    simp only [tstep, Ctx.run, if_true, Comp.run_bind, wq, Sum.elim_inr, Sum.elim_inl, Nat.cast_one, one_mul]
    rw [← add_zero (_ / _)]
    refine (hT m (l, t, f, before shape π true q u f a) (l, t, f', before shape π true q u' f' a') r L L'
      ⟨rfl, rfl, hf.1, before_rel hu hf q⟩ (hL.frame List.prefix_rfl List.prefix_rfl) hm).bind ?_
    rintro ⟨⟨⟨o, w⟩, z⟩, y⟩ - ⟨⟨⟨o', w'⟩, z'⟩, y'⟩ - ⟨⟨e1, e2, e3, e4, e5⟩, hs, hz, hK⟩
    dsimp only at e1 e2 e3 e4 e5 hs hz hK
    rw [hd _ hu.pw e2, hd (d₁ := d') _ (by rw [hu.eq]) e3]
    have hj := job_rel hu q
    have ha : RT π (fr π d x x' q.second a.idx (ksOf u u')) (after ef ob blank X π true q u w z)
        (after ef ob blank X π true q u' w' z') ∧ (after ef ob blank X π true q u w z).2.2.2.idx = z.2.2.2.idx := by
      rw [after_eq, after_eq, hj.1, e1, show u'.tried = u.tried by rw [hu.eq]]
      split
      · rename_i c
        rw [← e4 c.2]
        exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, RA.guess (by rintro rfl; cases hj.2 c.1) hs.2.2 _⟩, guessAt_idx ..⟩
      · exact ⟨hs, rfl⟩
    refine .pure ?_
    rcases e5 with ⟨e5, hw, hp⟩ | ⟨e5, e9, e6, e7⟩
    · obtain ⟨_, e8⟩ := ha.1.2.2.2.eq
      refine .inl ⟨e5, hw, ⟨ha.1.1, ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.reframe _ _⟩, by simp only [GS.aux]; rw [e8], hz,
        hK.frame ha.1.2.2.2.idx.pre hp⟩
    · have c : (q.job u).isSome := by
        cases c : q.job u; exacts [by simp [c, xOf] at e9, rfl]
      refine .inr ⟨e7, hj.2 c, e2, e3, ⟨_, _, _, ha.1.2.2.2⟩, ?_⟩
      simp only [GS.aux]
      rw [after_eq, if_pos ⟨c, e5⟩, e6]
      exact guessAt_mem ..
  · exact .pure (.inl ⟨rfl, hu, ⟨rfl, rfl, hf⟩, hc, rfl, hL⟩) _

open Classical in
/-- The state after the draw of `w` with the input `x`. -/
noncomputable def afterDraw (π : Par) (D : PMF Bytes) (w x : Bytes) (s : GS ef ob blank X) : GS ef ob blank X :=
  ({ s.1 with pw := some (D, w) }, s.2.1, s.2.2.1, s.2.2.2.1, { s.2.2.2.2 with
    second := false, x := x, spent := s.2.2.2.2.spent || decide ¬ Dict π.g' π.p D })

def inp (C : Ctx ef blank) (w : Bytes) : Bytes := first num(digestBytes) (C.f (domain ++ frame "input" [w]))

theorem run_draw {s : GS ef ob blank X} (h : s.1.pw = none) (b D t L) :
    C.run (tstep ef ob blank hard S X ver shape rates π true b (.inr (.inl (.draw D))) s) t L =
      D.map fun w => (((), afterDraw π D w (inp C w) s), t, L) := by
  obtain ⟨u, l, t, f, a⟩ := s
  dsimp only at h
  simp only [tstep, before, after, Ctx.run, if_true, stepS, Site.step, h, Option.isSome_none, Bool.false_eq_true, if_false, drawn,
    Comp.sim_map, Comp.sim_coin, bind_map_left, Comp.coin_bind, Comp.run_sample, Comp.run_map, blk, alone, hon,
    Comp.subst_ask, Comp.run_ask, prodH, C.fixed, PMF.pure_map]
  rfl

theorem GR.draw {x x' m} {s s' : GS ef ob blank X × C.ρ × Cells} (h : GR π none none x x' m s s') (D w w' y y') :
    GR π (some (D, w)) (some (D, w')) y y' (m + 1) (afterDraw π D w y s.1, s.2) (afterDraw π D w' y' s'.1, s'.2) := by
  obtain ⟨⟨u, l, t, f, a⟩, r, L⟩ := s
  obtain ⟨⟨u', _, _, f', a'⟩, _, L'⟩ := s'
  obtain ⟨hu, ⟨⟨⟩, ⟨⟩, hf⟩, hc, ⟨⟩, ⟨δ, z, hz, hL⟩⟩ := h
  simp only [frOf, GS.aux, unsec] at hu hf hL hc
  obtain ⟨hl, e⟩ := hf.2.eq
  refine ⟨⟨by simp only [afterDraw]; rw [hu.eq], rfl, rfl, hu.opened.imp (by simp), hu.made.imp (by simp),
      hu.jobs.imp fun _ _ e => rel_imp e (by simp)⟩,
    ⟨rfl, rfl, hf.1, ⟨hl, ?_⟩, rfl, hf.2.card, ?_, by simp [frOf, fr], rfl, hf.2.idx.1, hf.2.idx.2, hf.2.idx.3, hf.2.idx.4⟩,
    rfl, rfl, δ, z, by omega, hL.1, hL.2, hL.3, hL.4, hL.5⟩
  · cases a; cases a'; cases e; rfl
  · rintro ⟨_, ⟨⟩, e⟩
    exact ⟨by simp [afterDraw, unsec, e], hf.2.pre rfl⟩

theorem GR.init {t} : GR (C := C) (X := X) π none none [] [] 0 (({}, [], X.init, {}, {}), t, []) (({}, [], X.init, {}, {}), t, []) :=
  ⟨⟨rfl, rfl, rfl, .nil, .nil, .nil⟩, ⟨rfl, rfl, rfl, ⟨_, rfl⟩, rfl, by simp [unsec, Aux.cand], by simp [frOf, fr],
    fun _ => ⟨rfl, rfl⟩, rfl, List.prefix_rfl, fun _ => rfl, .nil, by simp [unsec]⟩, rfl, rfl,
    fun _ => List.replicate 32 0, [], le_rfl, fun _ => by simp, fun _ _ => rfl, fun _ => rfl, fun _ _ => .none,
    by simp [Log.get]⟩

theorem run_top (b) (A : Adv M Leak Op Op.Ans α) (t) :
    C.run (top ef ob blank hard S X ver shape rates π true b A) t [] =
      (A.run (Comp.compose (tstep ef ob blank hard S X ver shape rates π true b) (prodH C.g cellH))
        (({}, [], X.init, {}, {}), t, [])).map fun o => ((o.1, o.2.1), o.2.2) := Comp.run_sim ..

theorem SR.within {d d' s s'} (h : SR d d' s s') (w : s.Within π) : s'.Within π := by
  have := h.law
  rw [h.eq]
  refine ⟨w.1, fun e he => ?_⟩
  have w := w.2
  rw [h.pw] at w
  cases he
  rcases d with _ | d <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this
  exact this ▸ w d rfl

theorem SR.view {d s s'} (h : SR d d s s') : s'.view = s.view := by rw [h.eq, ← h.pw]; rfl

/-- The data keys do not show: on runs within the budget in which the password's input is no candidate, changing
the bit raises the probability of an event on the view by at most `q² / 2^256`. -/
theorem free_swap_view {qH q : ℕ} {A : Adv M Leak Op Op.Ans α} {b : Bool} {w : M.E ⊕ Bytes → ℕ} (hA : Bounded A qH q w) (b' : Bool) (E : α → Site Unit Unit Unit → Prop) :
    Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b A))
      (fun o => E o.1 o.2.1.view ∧ o.2.1.Within π ∧ ¬ o.2.aux.spent ∧ o.2.aux.Good) ≤
    Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b' A))
      (fun o => E o.1 o.2.1.view ∧ o.2.1.Within π ∧ ¬ o.2.aux.spent ∧ o.2.aux.Good) + (q : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  rw [runIdeal_eq, runIdeal_eq]
  refine transfer₁ fun ω => ?_
  rw [ev_cellW ω q, ev_cellW ω q, run_top, run_top, PMF.map_comp, PMF.map_comp, Privacy.Pr_map, Privacy.Pr_map, sq,
    mul_div_assoc]
  refine (Comp.run_lift_idx (w := wq) (v := wq) (ε := q / 2 ^ 256)
    (fun k s s' => ∃ m d x, m + k ≤ q ∧ GR (C := ctxOf ω q) π d d x x m s s') ?_ hA.2 hA.2
    ⟨0, none, [], by simp, .init⟩).pr_le ?_
  · rintro z k s s' ⟨m, d, x, hm, h⟩
    by_cases e : d = none → ∀ D, z ≠ .inr (.inl (.draw D))
    · exact .map_iff ((tstep_lift h (.inl rfl) b b' z e (by change _ ≤ q; omega)).mono
        (fun _ _ e => e.elim (fun e => ⟨e.1, _, d, x, by omega, e.2⟩) fun e => absurd rfl e.1) le_rfl)
    · simp only [not_forall, not_not] at e
      obtain ⟨rfl, D, rfl⟩ := e
      have := h.1.eq
      refine .map_iff ?_
      change Lift _ _ ((ctxOf ω q).run _ s.2.1 s.2.2) ((ctxOf ω q).run _ s'.2.1 s'.2.2)
      rw [run_draw (C := ctxOf ω q) h.1.pw, run_draw (C := ctxOf ω q) (by rw [this])]
      exact .of_map _ _ _ (fun w _ => ⟨rfl, m + 1, _, _, by simp [wq] at hm; omega, h.draw D w w _ _⟩) _
  · rintro ⟨a, ⟨u, _, _, _, c⟩, _⟩ ⟨_, ⟨u', _, _, _, c'⟩, _⟩ ⟨⟨⟩, _, _, d, x, -, h, ⟨-, -, -, ha⟩, -⟩ ⟨e1, e2, e3⟩
    refine ⟨(congrArg (E a) h.view).mpr e1, h.within e2, ?_⟩
    obtain ⟨_, e⟩ := ha.eq
    have hx := ha.x
    cases c; cases c'
    simp only [GS.aux, Function.comp, unsec, frOf, fr] at e3 e hx ⊢
    cases e; cases hx; exact e3

theorem free_swap {qH q : ℕ} {A : Adv M Leak Op Op.Ans α} {b : Bool} {w : M.E ⊕ Bytes → ℕ} (hA : Bounded A qH q w) (b' : Bool) (E : α → Prop) :
    Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b A))
      (fun o => E o.1 ∧ o.2.1.Within π ∧ ¬ o.2.aux.spent ∧ o.2.aux.Good) ≤
    Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b' A))
      (fun o => E o.1 ∧ o.2.1.Within π ∧ ¬ o.2.aux.spent ∧ o.2.aux.Good) + (q : ℝ≥0∞) ^ 2 / 2 ^ 256 :=
  free_swap_view hA b' fun a _ => E a

end Sylvanite.Pw.Raid
