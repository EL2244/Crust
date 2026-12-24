import Sylvanite.Spec.Code.Pw.LimitRaidPlay
import Sylvanite.Proof.Impl.Pw.LimitPlay
import Sylvanite.Proof.Impl.Pw.RaidPlays
import Sylvanite.Proof.Math.Passwords.LimitRaid
/-! The code games of LimitRaidPlay follow the hardening games behind the layers of Spec/Passwords/LimitRaid. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
set_option linter.unusedSectionVars false
open Sylvanite.Pw Sylvanite.Pw.Harden Sylvanite.Pw.Raid Sylvanite.Pw.Limit HardenPlay Sylvanite.Comp

section
variable {η K St SK β β' : Type} {ans : ∀ q : Call K St SK, η → q.Ans × η} {R : β → β' → Prop} {P : β' → Prop}
theorem calm_exec {p : Hon K St SK β'} (c : Deaf P p) (h b h') (e : exec ans p h = some (b, h')) : P b := by
  induction p generalizing h with
  | pure a => cases e; exact c
  | query q k ih => exact ih _ (c.2 _) _ e
  | sample => cases e
theorem Agrees.calm {r p} (h : Agrees ans R r p) (c : Deaf P p) : Agrees ans (fun a b => R a b ∧ P b) r p :=
  h.and (calm_exec c)
theorem Agrees.alone {γ} {R : β → Unit → Prop} {R' : γ → β' → Prop} {r} {f : β → γ} {b} (h : Agrees ans R r (Pure.pure ()))
    (e : ∀ a, R a () → R' (f a) b) : Agrees ans R' (f <$> r) (Pure.pure b) := h.map (k := fun _ => b) fun a _ => e a
theorem Step.calm {r p} (h : Step ans R r p) (c : Deaf P p) : Step ans (fun a b => R a b ∧ P b) r p := by
  cases h with
  | det h => exact .det (h.calm c)
  | coin D h => exact .coin D fun i hi => (h i hi).calm (c i)
end

namespace LimitPlay
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK T : Type} {I : host.Host η K St SK} (H : HostSpec I)
  {J : limit.Ledger T} (S : LedgerSpec J)

include H in
theorem enrolled_guarded (l p secret resp) : Guarded S l 0 (enrolled I J l p secret resp) (fun e => .inl (e, p))
    (HardenPlay.enrolled I p secret resp).run .inr bad := by
  have := (guard_eq S (fun h => harden.enrolled I h p secret.deref (str resp)) l 0#usize p).map
    (f := Sum.map id (Except.map bV)) (k := Except.map bV) (yes' := .inr) (b' := bad) (fun _ => rfl) (fun _ => rfl)
    fun _ => (bad_map ..).symm
  rw [HardenPlay.enrolled, ExceptT.run_map, enrolled]
  simp only [enrolled_late H.calm S.settles]
  exact this

include H in
theorem verified_guarded (l p stale resp) : Guarded S l 0 (verified I J l p stale resp) (fun e => .inl (e, p))
    (HardenPlay.verified I p stale resp).run .inr bad := by
  rw [verified]
  simp only [verified_late H.calm S.settles]
  exact guard_eq S (fun h => harden.verified I h p stale (str resp)) l 0#usize p

theorem agrees_shape {β β'} {R : β → β' → Prop} {k} {f : _ → Run η β} {p}
    (h : ∀ x : Option host.Shape, x.map shapeV = H.shape (sV k) → Agrees H.ans R (f x) p) :
    Agrees H.ans R ((fun h => Run.val (I.shape h k) h) >>= f) p := fun s => by
  obtain ⟨x, ex, hx, -⟩ := WP.spec_imp_exists (H.shapes s k)
  simpa only [Bind.bind, StateT.bind, Run.val, ex, Code.value_ok, Option.map_some, Option.bind_some] using h x hx s

theorem set_self {α} {l : List (Option α)} {i a} (h : l[i]?.join = some a) : l.set i (some a) = l := by
  obtain ⟨x, e⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 h)
  rw [← e, List.set_getElem_self]

theorem view_update {u} (L : Fin u → T) (l t) :
    (fun j => S.view (Function.update L l t j)) = Function.update (fun j => S.view (L j)) l (S.view t) :=
  Function.comp_update S.view L l t

variable (rate : quota.Rate) {zero : T} (hz : S.view zero = fun _ => 0) (u t₀ t₁ : ℕ)

section
variable [Pw.Raid.Channel]
open RaidPlay

include H in
theorem finish_guarded (l) {s : RaidPlay.Site K St SK} {i j} (h : s.jobs[i]?.join = some j) (resp rogue) :
    Guarded S l 0 (finish I J l s i j resp rogue) (fun e => (.error e, s)) ((s.close i).finish I j resp rogue) id
      (bad ·.1) := by
  have e := set_self h
  obtain ⟨_, _, p, _ | _ | _⟩ := j
  · exact (enrolled_guarded H S _ _ _ _).map (fun _ => by simp [e]) (fun _ => rfl) fun _ => (bad_map ..).symm
  all_goals exact (verified_guarded H S _ _ _ _).map (fun _ => by simp [e]) (fun _ => rfl) fun _ => (bad_map ..).symm

structure RaidOf (c : RaidPlay.Site K St SK × (Fin u → T)) (x : (Seen × (Fin u → Ledger)) × Raid.Site K St SK) : Prop where
  site : SiteOf c.1 x.2
  seen : x.1.1 = x.2.seen
  named : x.2.Named
  led : x.1.2 = fun l => S.view (c.2 l)

theorem RaidOf.failed {s : RaidPlay.Site K St SK} {L w s'} (h : RaidOf S u (s, L) (w, s')) {x y : Bool} (e : x = y) :
    RaidOf S u ({ s with book.failed := x }, L) (w, { s' with failed := y }) := by
  obtain ⟨⟨e', h0, h1, h2, h3, h4, h5, h6⟩, a, b, c⟩ := h
  cases e'; cases e
  exact ⟨⟨rfl, h0, h1, h2, h3, h4, h5, h6⟩, a, b, c⟩

/-- A step that opened no record. -/
theorem RaidOf.still {s : RaidPlay.Site K St SK} {L w s'} (h : RaidOf S u (s, L) (w, s')) (drift) {q} (hq : Op.last q)
    {old : RaidPlay.Site K St SK} (e : s.view.opened = old.view.opened) :
    RaidOf S u ({ s with book.failed := s.book.failed || (drift && s.view.drifts false q old.view) }, L) (w, s') := by
  rw [drifts_last hq e, Bool.and_false, Bool.or_false]; exact h

/-- The second step when a unit is left. -/
theorem finish_done {s : RaidPlay.Site K St SK} {L s'} (h : RaidOf S u (s, L) ((s'.seen, fun l => S.view (L l)), s')) {i j}
    (g : s.jobs[i]?.join = some j) (g' : s'.jobs[i]?.join = some j.view) {resp} (hr : long resp) (rogue) (l now) {L₁}
    (e : reserve (rateV rate) now.val (S.view (L l)) 0 = .ok L₁) :
    Agrees H.ans (fun o c => o.1.1 = c.1 ∧ RaidOf S u (o.1.2, Function.update L l o.2) ((s'.seen.finish i c.1,
        Function.update (fun l => S.view (L l)) l (settle (rateV rate) L₁ 0 (bad c.1))), c.2))
      (finish I J ⟨L l, rate, now⟩ s i j resp rogue) ((s'.close i).finish j.view resp rogue) := by
  have wf := h.site.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))
  have a := (finish_guarded H S ⟨L l, rate, now⟩ g resp rogue).done (RaidPlay.finish_agrees H (h.site.close i) wf hr rogue) e
  obtain ⟨_, p, f, x, y⟩ := finish_form s' g' resp rogue
  refine (a.and (P := fun c => ∃ a, c = f a) fun s b s' e => ?_).mono ?_
  · rw [x, exec_map] at e
    obtain ⟨o, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, rfl⟩
  · rintro ⟨_, t⟩ _ ⟨⟨r, rfl, ⟨e₁, e₂⟩, e₃⟩, a, rfl⟩
    exact ⟨e₁, e₂, (y a).1.symm, (y a).2 h.named, by dsimp only at e₃ ⊢; rw [view_update, e₃, e₁]⟩

theorem finish_refused {s : RaidPlay.Site K St SK} {s'} (h : SiteOf s s') (L : Fin u → T) {i j}
    (g : s.jobs[i]?.join = some j) {resp} (hr : long resp) (rogue) (l now) {x}
    (e : reserve (rateV rate) now.val (S.view (L l)) 0 = .error x) :
    Agrees H.ans (fun o (_ : Unit) => o.1 = (.error x, s) ∧ (fun l => S.view (L l)) = fun k => S.view (Function.update L l o.2 k))
      (finish I J ⟨L l, rate, now⟩ s i j resp rogue) (Pure.pure ()) :=
  have wf := h.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))
  ((finish_guarded H S ⟨L l, rate, now⟩ g resp rogue).refused (RaidPlay.finish_agrees H (h.close i) wf hr rogue) e).mono
    fun _ _ y => ⟨y.1, by rw [view_update, y.2, Function.update_eq_self]⟩

variable (Tm : Tame H.ans) (rates : Array quota.Rate 2#usize)
include Tm

attribute [local irreducible] RaidPlay.Site.send Raid.Site.send RaidPlay.Site.finish Raid.Site.finish finish

omit Tm in
noncomputable def stepD (shape : Bytes → Option Shape) (rates : Rate × Rate) (b drift : Bool) (q : Op) (s : Raid.Site K St SK) : Hon K St SK (q.Ans × Raid.Site K St SK) :=
  (fun o => (o.1, { o.2 with failed := o.2.failed || (drift && o.2.drifts false q s) })) <$> Raid.Site.step shape rates b q s

theorem raid_step {α} (b drift : Bool) (judge : α → _) (q l now)
    (s L) (s' : Raid.Site K St SK) (hq : (RaidPlay.raid I H.ans rates b judge).small q) (hn : now.1 < 2 ^ 64)
    (hs : RaidOf S u (s, L) ((s'.seen, fun l => S.view (L l)), s')) :
    Step H.ans (fun a b => a.1 = b.1 ∧ RaidOf S u a.2 b.2)
      ((raid I H.ans J rate zero u t₀ t₁ rates b drift judge).step (q, l, now) (s, L))
      ((fun o => (o.1.1, o.1.2, o.2)) <$> ((Raid.front H.shape (rateV rate) u t₀ t₁).step (q, l, now)
        (s'.seen, fun l => S.view (L l))).sim (stepD H.shape (ratesV rates) b drift) s') := by
  have site : SiteOf s s' := hs.site
  have res : ∀ {o}, reserve (rateV rate) now (S.view (L l)) 0 = o →
      reserve (rateV rate) (u64 now).val (S.view (L l)) 0 = o := fun e => by rwa [u64_val hn]
  have ej : ∀ j : ℕ, s'.jobs[j]?.join = s.jobs[j]?.join.map RaidPlay.Job.view := fun j => by
    rw [site.eq]; simp only [RaidPlay.Site.view, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
  have plain (c : Op.last q = false) : Step H.ans (fun a b => a.1 = b.1 ∧ RaidOf S u a.2 b.2)
      (((RaidPlay.Site.step I H.ans rates b q s).map (Functor.map fun o => (o.1, o.2, L))).map (Functor.map fun o => (o.1,
        { o.2.1 with book.failed := o.2.1.book.failed || (drift && o.2.1.view.drifts false q s.view) }, o.2.2)))
      ((fun o => (o.1.1, o.1.2, o.2)) <$> ((fun a => (a, s'.seen.note q a, fun l => S.view (L l))) <$>
        Comp.ask (R := Op.Ans) q).sim (stepD H.shape (ratesV rates) b drift) s') := by
    rw [sim_map, sim_ask, PMF.map_comp]
    simp only [stepD, Functor.map_map, Function.comp_def]
    refine (((RaidPlay.raid_follows H Tm rates b fun (_ : α) _ => True).step q s s' hq site).calm
      (step_calm _ _ b _ c s')).map ?_
    rintro ⟨_, t⟩ ⟨_, t'⟩ ⟨⟨rfl, y⟩, c, n⟩
    obtain rfl : t' = t.view := y.eq
    exact ⟨rfl, RaidOf.failed S u (w := (_, _)) ⟨y, c.symm, n hs.named, rfl⟩ (by rw [site.eq]; rfl)⟩
  cases q
  case' reply j resp => skip
  case' deliver j n => skip
  any_goals exact plain rfl
  all_goals simp only [raid, step, Raid.front]
  · rw [PMF.pure_map, seen_job, ej]
    rcases g : s.jobs[j]?.join with _ | job
    · exact .det (.pure ⟨rfl, hs.still S u drift rfl rfl⟩)
    have wf := site.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))
    have snd := (RaidPlay.send_agrees H Tm rates site wf.2.1 wf.2.2.1 hq).calm (send_calm' ..)
    have snj : ∀ h o, s.send I rates job.tenant job.msg n h = some o → o.1.2.jobs = s.jobs := by
      unfold RaidPlay.Site.send
      intro h o e
      obtain ⟨⟨⟨_ | _, _⟩, _⟩, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e <;> rfl
    replace snd : Agrees H.ans (fun (a : _ × RaidPlay.Site K St SK) (b : Except Err Bytes × Raid.Site K St SK) =>
        (a.1 = b.1 ∧ (∀ r, a.1 = .ok r → long r) ∧ a.2.jobs = s.jobs ∧ b.2.jobs = s'.jobs ∧
        a.2.view.opened = s.view.opened) ∧ RaidOf S u (a.2, L) ((b.2.seen, fun l => S.view (L l)), b.2) ∧ b.2.seen = s'.seen) _ _ :=
      fun h => let ⟨a, b, h', e, e', ⟨x, y, z⟩, c₁, c₂, c₃⟩ := snd h
        ⟨a, b, h', e, e', ⟨x, z, snj _ _ e, c₂, by rw [← y.eq, ← site.eq, c₃]⟩,
          ⟨y, rfl, fun j hj => hs.named j (c₂ ▸ hj), rfl⟩, c₁⟩
    refine .det ?_
    rcases hr : reserve (rateV rate) now (S.view (L l)) 0 with e | L₁ <;> dsimp only [Option.map_some] <;>
      rw [sim_map, sim_ask] <;>
      simp only [Option.map_some, Option.elim_some, stepD, Raid.Site.step, ej, g, map_bind, Functor.map_map]
    · rw [Comp.map_def]
      refine Agrees.bind snd ?_
      rintro ⟨x | resp, t⟩ ⟨_, t'⟩ ⟨⟨rfl, z, j₁, j₂, o⟩, y, c⟩
      · exact .pure ⟨rfl, c ▸ y.failed S u (by rw [drifts_last rfl o, y.site.eq]; simp [Site.drifts, Site.given]; rfl)⟩
      · dsimp only
        rw [Functor.map_map]
        refine (finish_refused H S rate u y.site L (j₁ ▸ g) (z _ rfl) false l _ (res hr)).alone ?_
        rintro ⟨_, x⟩ ⟨rfl, v⟩
        obtain rfl : t' = t.view := y.site.eq
        refine ⟨rfl, RaidOf.failed S u (s := t) (s' := t.view) (L := Function.update L l x)
          (w := (s'.seen, _)) ⟨y.site, c.symm, y.named, v⟩ ?_⟩
        exact (congrArg (t.book.failed || drift && ·) (drifts_last rfl o)).trans (by simp [Site.drifts, Site.given]; rfl)
    · refine Agrees.bind snd ?_
      rintro ⟨x | resp, t⟩ ⟨_, t'⟩ ⟨⟨rfl, z, j₁, j₂, o⟩, y, c⟩
      · exact .pure ⟨rfl, c ▸ y.failed S u (by rw [y.site.eq, site.eq]; rfl)⟩
      · dsimp only
        rw [Functor.map_map, Functor.map_map]
        refine Agrees.map (finish_done H S rate u y (j₁ ▸ g) (by rw [j₂, ej, g]; rfl) (z _ rfl) false l _ (res hr)) ?_
        rintro ⟨⟨_, a⟩, x⟩ ⟨_, a'⟩ ⟨rfl, v⟩
        obtain rfl : a' = a.view := v.site.eq
        exact ⟨rfl, c ▸ v.failed S u (by rw [site.eq]; rfl)⟩
  · rw [PMF.pure_map, seen_job, ej]
    rcases g : s.jobs[j]?.join with _ | job
    · exact .det (.pure ⟨rfl, hs.still S u drift rfl rfl⟩)
    have wf := site.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))
    have g' : s'.jobs[j]?.join = some job.view := by rw [ej, g]; rfl
    have lets := seen_lets H.shape hs.named (List.mem_of_getElem? (Option.join_eq_some_iff.1 g'))
      (by simpa [RaidPlay.Job.view, waitingV, recordV, bV, bytesV] using wf.1.handle)
    have hb : s'.bends H.shape job.view.p.record.kref = (s.book.holds (bV job.p.record.kref) &&
        !((H.shape job.view.p.record.kref).any Channel.lets && bV job.p.record.kref ∈ s.book.secrets.map Prod.fst)) := by
      rw [site.eq]; rfl
    have hh : s'.holds job.view.p.record.kref = s.book.holds (bV job.p.record.kref) := by rw [site.eq]; rfl
    refine .det ?_
    rw [Option.elim_some, map_bind]
    refine agrees_shape H fun x hx => ?_
    have ev : (H.shape job.view.p.record.kref).any Channel.lets = x.any (Channel.isOpen && ·.verifiable) := by
      rw [show H.shape job.view.p.record.kref = x.map shapeV by
        rw [hx]; simp [sV, bV, RaidPlay.Job.view, waitingV, recordV, alloc.vec.Vec.deref]]; cases x <;> rfl
    rw [hh, ev] at lets
    rw [ev] at hb
    by_cases c : s.book.holds (bV job.p.record.kref) ∨ x.any (Channel.isOpen && ·.verifiable)
    · rcases hr : reserve (rateV rate) now (S.view (L l)) 0 with e | L₁ <;>
        simp only [Option.map_some, Option.filter_some, lets, c, decide_true, if_true, Functor.map_map]
      · refine (finish_refused H S rate u site L g hq _ l _ (res hr)).alone ?_
        rintro ⟨_, x⟩ ⟨rfl, v⟩
        exact ⟨rfl, RaidOf.still S u ⟨site, rfl, hs.named, v⟩ drift rfl rfl⟩
      · rw [sim_map, sim_ask]
        simp only [stepD, Raid.Site.step, g', Option.elim_some, hh, ev, hb, c, if_true, Functor.map_map]
        refine Agrees.map (finish_done H S rate u hs g g' hq _ l _ (res hr)) ?_
        rintro ⟨⟨_, a⟩, x⟩ ⟨_, a'⟩ ⟨rfl, v⟩
        obtain rfl : a' = a.view := v.site.eq
        exact ⟨rfl, v.failed S u (by rw [site.eq]; rfl)⟩
    · simp only [Option.map_some, Option.filter_some, lets, c, decide_false, if_false, Bool.false_eq_true]
      exact Agrees.pure ⟨rfl, hs.still S u drift rfl rfl⟩

include hz in
theorem raid_follows {α} (b drift : Bool) (win : ∀ {K St SK}, α → Raid.Site K St SK → Prop) :
    Follows H.ans (raid I H.ans J rate zero u t₀ t₁ rates b drift ((Raid.raid H.shape (ratesV rates) b win).judge))
      ((raidD H.shape (ratesV rates) b drift win).through (Raid.front H.shape (rateV rate) u t₀ t₁)) (RaidOf S u) :=
  have F := RaidPlay.raid_follows H Tm rates b win
  { init := .pure ⟨⟨by simp only [RaidPlay.Site.view]; congr, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩,
      rfl, by simp [Site.Named], by simp [hz, Raid.front]⟩
    tick := fun n _ _ h => ⟨F.tick n _ _ h.site, h.seen.trans (by simp [Site.seen, Game.through, raidD, Raid.raid]),
      h.named, h.led⟩
    judge := fun a _ _ h => F.judge a _ _ h.site
    step := by
      rintro ⟨q, l, now⟩ ⟨s, L⟩ ⟨⟨w, L'⟩, s'⟩ ⟨hq, hn⟩ hs
      obtain rfl : w = Site.seen s' := hs.seen
      obtain rfl : L' = fun l => S.view (L l) := hs.led
      exact raid_step H S rate u t₀ t₁ Tm rates b drift _ q l now s L s' hq hn hs }
end

structure RogueOf (c : HardenPlay.Shop K St × (Fin u → T)) (x : (List Bool × (Fin u → Ledger)) × Harden.Shop K St) : Prop where
  shop : ShopOf c.1 x.2
  seen : x.1.1 = x.2.open
  led : x.1.2 = fun l => S.view (c.2 l)

/-- The last step on an open call. -/
theorem shop_guarded (s : HardenPlay.Shop K St) (L : Fin u → T) {j job} (g : s.jobs[j]?.join = some job) (resp l now) :
    ∃ y, shopStep I H.ans J rate u t₀ t₁ (.finish j resp, l, now) (s, L) =
        (fun o => (o.1.1, o.1.2, Function.update L l o.2)) <$> y ∧
      Guarded S ⟨L l, rate, u64 now⟩ 0 y (fun e => (.error e, s)) (s.step I H.ans (.finish j resp)) id (bad ·.1) := by
  have e := set_self g
  obtain ⟨p, pw, secret | ⟨record, stale⟩⟩ := job <;> simp only [shopStep, HardenPlay.Shop.step, g]
  · refine ⟨_, ?_, (enrolled_guarded H S _ p secret resp).map (f := Sum.elim (fun x => (.error x.1,
      { s with jobs := s.jobs.set j (some ⟨x.2, pw, .inl secret⟩) })) _) (fun _ => by simp [e]) (fun _ => rfl) fun _ => rfl⟩
    rw [Functor.map_map]; congr 1; funext ⟨o, _⟩; cases o <;> rfl
  · refine ⟨_, ?_, (verified_guarded H S _ p stale resp).map (f := Sum.elim (fun x => (.error x.1,
      { s with jobs := s.jobs.set j (some ⟨x.2, pw, .inr (record, stale)⟩) })) _) (fun _ => by simp [e]) (fun _ => rfl) ?_⟩
    · rw [Functor.map_map]; congr 1; funext ⟨o, _⟩; rcases o with _ | _ | _ <;> rfl
    · rintro ((_|_|_|_|_|_|_|_) | _) <;> rfl

theorem shop_step (q l now) (s L) (s' : Harden.Shop K St) (hq : okRogue q) (hn : now.1 < 2 ^ 64) (hs : ShopOf s s') :
    Agrees H.ans (fun a b => (a.1 = b.1 ∧ RogueOf S u a.2 b.2) ∧ Made q s a.1)
      (shopStep I H.ans J rate u t₀ t₁ (q, l, now) (s, L))
      ((fun o => (o.1.1, o.1.2, o.2)) <$> ((rogueFront (rateV rate) u t₀ t₁).step (q, l, now)
        (s'.open, fun l => S.view (L l))).sim (Harden.Shop.step H.shape) s') := by
  have a := shop_agrees H q hq hs
  cases q <;> simp only [rogueFront]
  case finish j resp =>
    have o : s'.open.getD j false = s.jobs[j]?.join.isSome := by
      rw [hs.eq]; simp only [Shop.open, HardenPlay.Shop.view, List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases s.jobs[j]? with _ | _ | _ <;> rfl
    rw [o]
    rcases g : s.jobs[j]?.join with _ | job
    · simp only [shopStep, g]; exact .pure ⟨⟨rfl, hs, rfl, rfl⟩, by simp [HardenPlay.Made]⟩
    obtain ⟨y, e, G⟩ := shop_guarded H S rate u t₀ t₁ s L g resp l now
    rw [e]
    rcases hr : reserve (rateV rate) now (S.view (L l)) 0 with x | L₁
    · refine (G.refused a (by rwa [u64_val hn])).alone ?_
      rintro ⟨_, t⟩ ⟨rfl, v⟩
      exact ⟨⟨rfl, hs, rfl, by dsimp only at v ⊢; rw [view_update, v, Function.update_eq_self]⟩, by simp [HardenPlay.Made]⟩
    · dsimp only [Option.isSome_some]
      rw [sim_map, sim_ask, Functor.map_map]
      refine ((G.done a (by rwa [u64_val hn])).and (P := fun c => c.2.open = s'.open.set j false) fun h c h' x => ?_).map ?_
      · have : s'.jobs[j]?.join = some (jobV job) := by
          rw [hs.eq]; simp only [HardenPlay.Shop.view, List.getElem?_map, Option.join_eq_some_iff.1 g]; rfl
        obtain ⟨_, _, _ | _⟩ := job <;> simp only [Harden.Shop.step, this, jobV, Sum.map_inl, Sum.map_inr, id, exec_map] at x <;>
          obtain ⟨⟨_ | _, _⟩, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 x <;> simp [Shop.open, List.map_set]
      · rintro ⟨_, t⟩ ⟨_, _⟩ ⟨⟨⟨_, _⟩, rfl, ⟨⟨rfl, z⟩, m⟩, v⟩, c⟩
        exact ⟨⟨rfl, z, c.symm, by dsimp only at v ⊢; rw [view_update, v]⟩, m⟩
  all_goals rw [sim_map, sim_ask, Functor.map_map]
  · refine (a.calm (P := fun o => o.2.open = s'.open) ((Deaf.ask _).map fun _ _ => rfl)).map ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨⟨rfl, z⟩, m⟩, c⟩
    exact ⟨⟨rfl, z, c.symm, rfl⟩, m⟩
  on_goal 1 => refine (a.calm (enrol_calm ..)).map ?_
  on_goal 2 => refine (a.calm (verify_calm ..)).map ?_
  on_goal 3 => refine (a.calm (rekey_calm ..)).map ?_
  all_goals
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨⟨rfl, z⟩, m⟩, c⟩
    exact ⟨⟨rfl, z, c.symm, rfl⟩, m⟩

include hz in
theorem rogue_follows (win : ∀ {K St}, Harden.Shop K St → Bool) :
    Follows H.ans (rogue I H.ans J rate zero u t₀ t₁ win)
      ((Harden.rogue H.shape win).through (rogueFront (rateV rate) u t₀ t₁)) (RogueOf S u) where
  init := .pure ⟨⟨rfl, by simp, by simp, by simp⟩, rfl, by simp [hz, rogueFront]⟩
  tick _ _ _ h := h
  judge _ _ _ h := congrArg win h.shop.eq.symm
  step := by
    rintro ⟨q, l, now⟩ ⟨s, L⟩ ⟨⟨w, L'⟩, s'⟩ ⟨hq, hn⟩ hs
    obtain rfl : w = Shop.open s' := hs.seen
    obtain rfl : L' = fun l => S.view (L l) := hs.led
    exact .det ((shop_step H S rate u t₀ t₁ q l now s L s' hq hn hs.shop).mono fun _ _ x => x.1)

end LimitPlay
end Sylvanite.Impl.Pw
