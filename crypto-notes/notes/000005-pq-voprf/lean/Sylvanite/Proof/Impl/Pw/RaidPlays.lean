import Sylvanite.Spec.Code.Pw.RaidPlay
import Sylvanite.Proof.Impl.Pw.HardenPlays
/-! The code game of Spec/Code/Pw/RaidPlay follows the game of Spec/Passwords/HardenRaid. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.RaidPlay
open Sylvanite.Pw Sylvanite.Pw.Harden Sylvanite.Pw.Raid HardenPlay
variable [Pw.Raid.Channel]

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

def KindWf : Kind → Prop
  | .set secret => secret.length = 32
  | _ => True

def JobWf (j : Job St) : Prop := WaitingWf j.p ∧ j.tenant.length < 2 ^ 20 ∧ long j.msg ∧ KindWf j.kind

structure SiteOf (s : Site K St SK) (s' : Raid.Site K St SK) : Prop where
  eq : s' = s.view
  secrets : ∀ k ∈ s.book.secrets, k.1.length < 2 ^ 20
  keys : ∀ k ∈ s.book.keys, k.1.length < 2 ^ 20
  pw : ∀ d ∈ s.book.pw, d.2.length < 2 ^ 20
  cache : ∀ e ∈ s.book.cache, e.2.length < 2 ^ 20
  jobs : ∀ j, some j ∈ s.jobs → JobWf j
  opened : ∀ o ∈ s.opened, OpenedWf o
  made : ∀ m ∈ s.book.made, short [m.tenant, m.account, m.record]

theorem mem_snoc {α} {P : α → Prop} {l l' : List α} (h : ∀ x ∈ l, P x) (h' : ∀ x ∈ l', P x) : ∀ x ∈ l ++ l', P x :=
  List.forall_mem_append.2 ⟨h, h'⟩

theorem begin_agrees {s : Site K St SK} {s'} (hs : SiteOf s s') {c} (hc : okCfg c) {f f'}
    (hf : ∀ w v, WebIs w v → AgreesE H.ans (Began fun a b => a = b ∧ KindWf a) (f w) (f' v)) :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ SiteOf a.2 b.2) (s.begin c f) (s'.begin c f') := by
  obtain ⟨rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hs
  unfold Site.begin Raid.Site.begin
  refine Agrees.bind ((web_agrees H hc h1).bind hf) ?_
  rintro (e | ⟨m, p, a⟩) (e' | ⟨_, _, b⟩) y
  · cases y
    exact .pure ⟨rfl, by simp [Site.view], h0, h1, h2, h3, by simpa using h4, h5, h6⟩
  · exact y.elim
  · exact y.elim
  obtain ⟨rfl, rfl, wf, lm, rfl, r⟩ := y
  refine .pure ⟨rfl, by rcases a with _ | ⟨_ | _, _⟩ | _ <;> simp [Site.view, Job.view, waitingV, recordV], h0, h1, h2, h3, fun j hj => ?_, h5, h6⟩
  simp only [List.mem_append, List.mem_singleton, Option.some.injEq] at hj
  rcases hj with hj | rfl
  exacts [h4 j hj, ⟨wf, hc.1 _ (by simp), lm, r⟩]

theorem finish_agrees {s : Site K St SK} {s'} (hs : SiteOf s s') {j : Job St} (wf : JobWf j) {resp} (hr : long resp)
    (rogue) : Agrees H.ans (fun a b => a.1 = b.1 ∧ SiteOf a.2 b.2) (s.finish I j resp rogue)
      (s'.finish j.view resp rogue) := by
  obtain ⟨rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hs
  obtain ⟨t, m, p, secret | ⟨record, stale⟩ | ⟨i, hid, stale⟩⟩ := j
  · have l : secret.length = 32 := wf.2.2.2
    have := enrolled_agrees H wf.1 (secret := buf secret) ((length_buf (by omega)).trans l) hr
    rw [bV_buf (by omega)] at this
    refine Agrees.map this ?_
    rintro (e | a) (e' | b) x
    · cases x; exact ⟨rfl, by simp [Site.view, Except.toOption], h0, h1, h2, h3, h4, h5, by simpa [Except.toOption] using h6⟩
    · exact x.elim
    · exact x.elim
    · obtain ⟨rfl, y⟩ := x
      refine ⟨rfl, rfl, h0, h1, h2, h3, h4, h5, mem_snoc h6 ?_⟩
      simpa [Except.toOption, short] using ⟨wf.2.1, wf.1.account, y⟩
  all_goals
    refine Agrees.map (verified_agrees H wf.1 stale hr) ?_
    rintro (e | a) (e' | b) x
    · cases x; exact ⟨rfl, by simp [Site.view, Job.view, Except.toOption, waitingV, Except.isOk, Except.toBool] <;> cases e <;> rfl, h0, h1, h2, h3, h4,
        by simpa [Except.toOption] using h5, h6⟩
    · exact x.elim
    · exact x.elim
    · obtain ⟨rfl, y⟩ := x
      exact ⟨rfl, by simp [Site.view, Job.view, Except.toOption, waitingV, openedV, Except.isOk, Except.toBool] <;> congr!, h0, h1, h2, h3, h4,
        mem_snoc h5 (by simpa [Except.toOption] using y), h6⟩

theorem SiteOf.close {s : Site K St SK} {s'} (hs : SiteOf s s') (j) : SiteOf (s.close j) (s'.close j) := by
  obtain ⟨rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hs
  exact ⟨by simp [Site.close, Raid.Site.close, Site.view, List.map_set], h0, h1, h2, h3,
    fun x hx => h4 x ((List.mem_or_eq_of_mem_set hx).resolve_right (by simp)), h5, h6⟩

theorem began_map {β β'} {R : β → β' → Prop} {g : β → Kind} {g' : β' → Kind} {x : Try η (Buf × harden.Waiting St × β)}
    {y : Party K St SK (Bytes × Waiting St × β')} (h : AgreesE H.ans (Began R) x y)
    (hg : ∀ a b, R a b → g a = g' b ∧ KindWf (g a)) :
    AgreesE H.ans (Began fun a b => a = b ∧ KindWf a) (Prod.map id (Prod.map id g) <$> x)
      (Prod.map id (Prod.map id g') <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun a b ⟨e₁, e₂, e₃, e₄, e₅⟩ => .pure ⟨e₁, e₂, e₃, e₄, hg _ _ e₅⟩

theorem set_ok (a : Buf) (b : Bytes) (h : Secret a b) : Kind.set (bV a) = .set b ∧ KindWf (.set (bV a)) :=
  ⟨by rw [h.1], by simpa [KindWf, bV, bytesV] using h.2⟩

variable (T : Tame H.ans) (rates : Array quota.Rate 2#usize)
include T

theorem send_agrees {s : Site K St SK} {s'} (hs : SiteOf s s') {tenant msg : Bytes} {n} (ht : tenant.length < 2 ^ 20)
    (hm : long msg) (hn : okNet n) :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ SiteOf a.2 b.2 ∧ ∀ r, a.1 = .ok r → long r) (s.send I rates tenant msg n)
      (s'.send H.shape (ratesV rates) tenant msg n) := by
  obtain ⟨rfl, h0, h1, h2, h3, h4, h5, h6⟩ := hs
  have lm : msg.length < 2 ^ 32 := hm.trans (by norm_num)
  unfold Site.send Raid.Site.send
  obtain ⟨live, hl⟩ : ∃ l, ((n.live.filterMap (s.book.secrets[·]?)).map fun k => (k.1, k)) = l := ⟨_, rfl⟩
  have hc : ∀ id, ∀ r ∈ (if n.hit id then s.book.cache.lookup id else none), r.length < 2 ^ 20 := fun id r hr => by
    split at hr
    · obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hr
      exact h3 (id, r) (by simp [e])
    · cases hr
  have key := AgreesE.call fun h => serve_spec H.logging mapCache mapTable_spec h (vecOf (live.map named)).deref _ rates
    (str tenant) (str msg) (u64 n.now) (s.table, n.full) (mapCache_spec hc) ((length_str lm).trans_lt hm)
  have lv : keysV (vecOf (live.map named)).deref.val = live := by
    have := List.length_filterMap_le (s.book.secrets[·]?) n.live
    have := hn.1
    rw [deref_val, vecOf_val (by simp [← hl]; omega)]
    refine keysV_named fun k hk => lt32 ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hl ▸ hk)
    obtain ⟨i, -, e⟩ := List.mem_filterMap.1 hx
    exact h0 _ (List.mem_of_getElem? e)
  rw [lv, sV_str (lt32 ht), sV_str lm, u64_val hn.2] at key
  have key := key.and (P := fun b => ∀ o, b = .ok o → ∀ x ∈ o.2.1, x.2.length < 2 ^ 20) fun _ _ _ e o ho => by
    subst ho
    obtain ⟨_, _, -, e⟩ := exec_bind_ok e
    obtain ⟨_, _, -, e⟩ := exec_bind_ok e
    exact T.logs.fresh e
  subst hl
  refine Agrees.bind (Agrees.logs key s.book.asked) ?_
  rintro ⟨e | a, l⟩ ⟨e' | b, _⟩ ⟨⟨x, y⟩, rfl⟩
  · cases x; exact .pure ⟨rfl, ⟨rfl, h0, h1, h2, h3, h4, h5, h6⟩, by simp⟩
  · exact x.elim
  · exact x.elim
  · obtain ⟨rfl, z⟩ := x
    refine .pure ⟨rfl, ⟨rfl, h0, h1, h2, mem_snoc (y _ rfl) h3, h4, h5, h6⟩, fun r hr => ?_⟩
    obtain ⟨_ | o, _⟩ := a <;> cases hr
    have := z o rfl
    simp [long, bV, bytesV] at this ⊢; omega

attribute [local irreducible] Site.send Raid.Site.send web Cfg.web Site.begin Raid.Site.begin Site.finish
  Raid.Site.finish

omit H T in
theorem _root_.Sylvanite.Impl.Pw.Step.map {η β β' γ γ' : Type} {ans : ∀ q : Call K St SK, η → q.Ans × η}
    {R : β → β' → Prop} {R' : γ → γ' → Prop} {r p} {f : β → γ} {g : β' → γ'} (h : Step ans R r p)
    (e : ∀ a b, R a b → R' (f a) (g b)) : Step ans R' (r.map (Functor.map f)) (g <$> p) := by
  cases h with
  | det h => rw [PMF.pure_map]; exact .det (h.map e)
  | coin D h => rw [PMF.map_comp]; exact .coin D fun i hi => (h i hi).map e

theorem raid_follows {α} (b : Bool) (win : ∀ {K St SK}, α → Raid.Site K St SK → Prop) :
    Follows H.ans (raid I H.ans rates b ((Raid.raid H.shape (ratesV rates) b win).judge))
      (Raid.raid H.shape (ratesV rates) b win) SiteOf where
  init := .pure ⟨by simp only [Site.view]; congr, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  tick _ _ _ := by rintro ⟨rfl, h⟩; exact ⟨rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  judge _ _ _ h := by rw [h.eq]; rfl
  step q s s' hq hs := by
    have ⟨e, h0, h1, h2, h3, h4, h5, h6⟩ := hs
    cases q with
    | key =>
      subst e
      refine .det (((Agrees.ask .gen).and (P := fun o => ∀ k ∈ o, k.2.2.length < 2 ^ 20) ?_).bind ?_)
      · rintro h _ _ ⟨⟩; exact T.gen h
      rintro (_ | ⟨sk, pk, kref⟩) _ ⟨rfl, y⟩
      · exact .pure ⟨rfl, hs⟩
      refine (Agrees.ask _).bind ?_
      rintro k _ rfl
      refine .pure ⟨rfl, rfl, mem_snoc h0 (by simpa using y _ rfl), mem_snoc h1 fun x hx => ?_, h2, h3, h4, h5, h6⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact y _ rfl
    | load pk kref =>
      subst e
      refine .det ((Agrees.ask _).map ?_)
      rintro k _ rfl
      refine ⟨rfl, rfl, h0, mem_snoc h1 fun x hx => ?_, h2, h3, h4, h5, h6⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact hq _ (by simp)
    | corrupt i =>
      subst e
      simp only [raid, Raid.raid, Site.step, Raid.Site.step, Site.view]
      rcases s.book.secrets[i]? with _ | k
      · exact .det (.pure ⟨rfl, hs⟩)
      · rw [Option.elim_some, Option.elim_some]
        exact .det ((Agrees.ask (.corrupt k.2)).map fun _ _ x => ⟨congrArg some x, rfl, h0, h1, h2, h3, h4, h5, h6⟩)
    | draw D =>
      subst e
      simp only [raid, Raid.raid, Site.step, Raid.Site.step, Site.view]
      split
      · exact .det (.pure ⟨trivial, hs⟩)
      · exact .coin D fun pw hp =>
          .pure ⟨trivial, rfl, h0, h1, by rintro _ ⟨⟩; exact hq pw hp _ (by simp), h3, h4, h5, h6⟩
    | send tenant msg n =>
      exact .det ((send_agrees H T rates hs (hq.1 _ (by simp)) hq.2.1 hq.2.2).mono fun _ _ x => ⟨x.1, x.2.1⟩)
    | enrol c account s₀ s₁ =>
      refine .det (begin_agrees H hs hq.1 fun w v hw => ?_)
      subst e
      by_cases l : s₀.length = 32 ∧ s₁.length = 32
      · simp only [l, and_self, not_true, if_false, decide_true, Pw.check, if_true, pure_bind, Site.view]
        rcases g : s.book.pw with _ | d
        · exact .throw _
        · exact began_map H (enrol_agrees H hw (hq.2 _ (by simp)) (h2 d g) (by cases b; exacts [l.1, l.2])) set_ok
      · simp only [l, not_false_iff, if_true, decide_false, Pw.check]
        exact .throw _
    | verify c account record =>
      refine .det (begin_agrees H hs hq.1 fun w v hw => ?_)
      subst e
      simp only [Site.view]
      rcases g : s.book.pw with _ | d
      · exact .throw _
      · exact began_map H (verify_agrees H hw (hq.2 _ (by simp)) (h2 d g) fun r hr =>
          hq.2 _ (by simp [show record = some r from hr])) fun _ _ e => ⟨by rw [e], trivial⟩
    | rekey c i =>
      refine .det (begin_agrees H hs hq fun w v hw => ?_)
      subst e
      simp only [Site.view, List.getElem?_map]
      rcases g : s.opened[i]? with _ | o
      · exact .throw _
      · exact began_map H (rekey_agrees H hw (h5 _ (List.mem_of_getElem? g))) set_ok
    | again c i guess =>
      subst e
      simp only [raid, Raid.raid, Site.step, Raid.Site.step, show s.view.made = s.book.made from rfl]
      rcases g : s.book.made[i]? with _ | m
      · exact .det (.pure ⟨rfl, hs⟩)
      have := h6 _ (List.mem_of_getElem? g)
      simp only [short, List.forall_mem_cons] at this
      rw [Option.elim_some, Option.elim_some]
      refine .det (begin_agrees H (c := { c with tenant := m.tenant }) hs
        ⟨by simpa [short] using ⟨this.1, hq.1.1 c.decoy (by simp)⟩, hq.1.2⟩ fun w v hw => ?_)
      simp only [Site.view]
      rcases g : s.book.pw with _ | d
      · exact .throw _
      · refine began_map H (verify_agrees H hw this.2.1 ?_ (by rintro _ ⟨⟩; exact this.2.2.1))
          fun _ _ e => ⟨by rw [e], trivial⟩
        cases guess with
        | none => exact h2 d g
        | some x => exact hq.2 _ (by simp)
    | deliver j n =>
      have ej : s'.jobs[j]?.join = s.jobs[j]?.join.map Job.view := by
        rw [e]; simp only [Site.view, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
      simp only [raid, Raid.raid, Site.step, Raid.Site.step, ej]
      rcases g : s.jobs[j]?.join with _ | job
      · exact .det (.pure ⟨rfl, hs⟩)
      have wf := h4 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))
      rw [Option.map_some, Option.elim_some, Option.elim_some]
      refine .det (Agrees.bind (send_agrees H T rates hs wf.2.1 wf.2.2.1 hq) ?_)
      rintro ⟨e | resp, t⟩ ⟨_, t'⟩ ⟨rfl, y, z⟩
      · exact .pure ⟨rfl, y⟩
      · exact Agrees.map (finish_agrees H (y.close j) wf (z _ rfl) false) fun _ _ w => ⟨by simp [w.1], w.2⟩
    | reply j resp =>
      have ej : s'.jobs[j]?.join = s.jobs[j]?.join.map Job.view := by
        rw [e]; simp only [Site.view, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
      simp only [raid, Raid.raid, Site.step, Raid.Site.step, ej]
      rcases g : s.jobs[j]?.join with _ | job
      · exact .det (.pure ⟨rfl, hs⟩)
      have wf := h4 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 g))
      rw [Option.map_some, Option.elim_some, Option.elim_some,
        show s'.bends H.shape job.view.p.record.kref = (s.book.holds (bV job.p.record.kref) &&
          !((H.shape job.view.p.record.kref).any Channel.lets && bV job.p.record.kref ∈ s.book.secrets.map Prod.fst)) by
          rw [e]; rfl,
        show s'.holds job.view.p.record.kref = s.book.holds (bV job.p.record.kref) by rw [e]; rfl]
      refine .det fun h => ?_
      obtain ⟨x, ex, hx, -⟩ := WP.spec_imp_exists (H.shapes h job.p.record.kref.deref)
      have ev : (H.shape job.view.p.record.kref).any Channel.lets = x.any (Channel.isOpen && ·.verifiable) := by
        rw [show H.shape job.view.p.record.kref = x.map shapeV by rw [hx]; simp [sV, bV, Job.view, waitingV, recordV, alloc.vec.Vec.deref]]; cases x <;> rfl
      simp only [Bind.bind, StateT.bind, Run.val, ex, Code.value_ok, Option.map_some, Option.bind_some, ev]
      split
      · refine (finish_agrees H (hs.close j) wf hq _).map ?_ h
        rintro ⟨_, t⟩ ⟨_, _⟩ ⟨rfl, rfl, k⟩
        cases e
        exact ⟨rfl, rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
      · exact Agrees.pure ⟨rfl, hs⟩ h
    | steal i =>
      subst e
      simp only [raid, Raid.raid, Site.step, Raid.Site.step, show s.view.made = s.book.made from rfl]
      rcases s.book.made[i]? with _ | m
      · exact .det (.pure ⟨rfl, hs⟩)
      · exact .det (.pure ⟨rfl, rfl, h0, h1, h2, h3, h4, h5, h6⟩)

end Sylvanite.Impl.Pw.RaidPlay
