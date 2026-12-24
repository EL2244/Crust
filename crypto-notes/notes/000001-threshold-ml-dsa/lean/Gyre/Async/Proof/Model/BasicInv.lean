import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Model.Count

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def EntryOk : Entry P A → Prop
  | .opn s => Ctx.openOk Faults.none s = true
  | .deal s b sts => s.t ≤ (Ctx.counted Faults.none s b sts).length ∧ memberSet s (sts.map (·.1)) = true ∧
      ∀ y ∈ sts, y.2.sid = s ∧ y.2.position = y.1 ∧ y.2.b = b
  | .msg s _ _ => s.hd.kind = .sign
  | .fix s acks => s.hd.kind ≠ .sign ∧ positionSet s.n' (acks.map (·.1)) = true ∧ s.n' - s.a' ≤ acks.length
  | _ => True

theorem valid_ok {c : Ctx K A P} {au : P → Signed P A → Bool} {w : ℕ} {lg : Log P A} {e : Entry P A}
    (h : c.valid Faults.none au w lg e = true) : EntryOk e := by
  cases e with
  | opn s =>
    simp only [Ctx.valid, Bool.and_eq_true] at h
    exact h.2
  | deal s b sts =>
    simp only [Ctx.valid, Ctx.stmtOk, none_apply, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_or, List.all_eq_true] at h
    exact ⟨h.2, h.1.1.2, fun y hy => ⟨(h.1.2 y hy).1.1.1, (h.1.2 y hy).1.1.2.1, (h.1.2 y hy).1.2⟩⟩
  | msg s j m =>
    simp only [Ctx.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  | fix s acks =>
    simp only [Ctx.valid, Ctx.fixOk, none_apply, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_or] at h
    exact ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2⟩
  | cls s => trivial
  | cert o js => trivial

def LogsOk (σ : State P A) : Prop := ∀ x ∈ σ.procs, ∀ w, ∀ e ∈ x.logs w, EntryOk e

theorem logsOk_reach (c : Ctx K A P) : ∀ σ, c.Reachable Faults.none σ → LogsOk σ := by
  refine reach_induct c Faults.none (fun x hx => by simp [State.init] at hx) fun s s' act _ hs h x' hx' w e he => ?_
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : s.procs[a]? with
  | none =>
    rw [(step_new h hn ha).2.2.2.2.1 w] at he
    cases he
  | some x =>
    rcases logs_origin h hn ha he with he | ⟨_, _, hv⟩
    · exact hs x (List.mem_of_getElem? hn) w e he
    · simp only [none_apply, Bool.false_or] at hv
      exact valid_ok hv

theorem openedAt_some {x : Proc P A} {s : Sid P A} {st : Step} {xs : List A} (h : x.openedAt s st = some xs) :
    .opened s st xs ∈ x.mem := by
  unfold Proc.openedAt at h
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some h
  cases z with
  | opened s' st' xs' =>
    dsimp only at hz'
    split at hz'
    · rename_i e1
      obtain ⟨rfl, rfl⟩ := e1
      cases hz'
      exact hz
    · cases hz'
  | _ => simp at hz'

theorem openedAll_some {x : Proc P A} {s : Sid P A} {sts : List Step} {vals : List (Step × List A)}
    (h : x.openedAll s sts = some vals) : ∀ y ∈ vals, .opened s y.1 y.2 ∈ x.mem := by
  intro y hy
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨st, -, hs⟩ := (mapM_some h).2 i y hi
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hs
  exact openedAt_some hx

theorem dealsFor_readsM {c : Ctx K A P} {F : Faults} {x : Proc P A} {s : Sid P A} {run : ℕ} {ds : List (Stmts P A)}
    (hF : F Flag.mulDealsShort = false) (h : c.dealsFor F x s run = some ds) (hrun : run ≠ 1) :
    c.readsM s (c.shapes F s ds) = true := by
  simp only [Ctx.dealsFor, if_neg hrun, hF, Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
  obtain ⟨d2, h2, h⟩ := h
  obtain ⟨hl2, hg2⟩ := mapM_range' h2
  match d2, hl2 with
  | [a, b], _ =>
    split at h
    · cases h
      simp_all [Ctx.readsM, Ctx.shapes, List.zipIdx]
    · obtain ⟨hl3, hg3⟩ := mapM_range' h
      match ds, hl3 with
      | [a', b', d'], _ =>
        obtain rfl : a' = a := Option.some.inj ((hg3 0 a' rfl).symm.trans (hg2 0 a rfl))
        obtain rfl : b' = b := Option.some.inj ((hg3 1 b' rfl).symm.trans (hg2 1 b rfl))
        simp_all [Ctx.readsM, Ctx.shapes, List.zipIdx]

def RunOk (c : Ctx K A P) (F : Faults) (s : Sid P A) (st : Step) (run : ℕ) (pub : Pub P A) : Prop :=
  c.hasStep F s pub st = true ∧ c.runsOn F s pub st = true ∧
    ((run = 1 ∧ pub.deals.length = 1) ∨
      (run = 2 ∧ c.modeOn F s pub st = .mul ∧ c.readsM s (c.shapes F s pub.deals) = true))

theorem gate_runOk {c : Ctx K A P} {x : Proc P A} {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A}
    (h : c.gate Faults.none x s st run = some pub) :
    RunOk c Faults.none s st run pub ∧ ∀ y ∈ pub.vals, .opened s y.1 y.2 ∈ x.mem := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨hds, z, -, hv, -⟩ := pubFor_some h1
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, -⟩ := h2
  refine ⟨⟨h3, h4, ?_⟩, openedAll_some hv⟩
  rcases h5 with rfl | ⟨rfl, hm⟩
  · simp only [Ctx.dealsFor, if_true] at hds
    exact .inl ⟨rfl, (mapM_range' hds).1⟩
  · exact .inr ⟨rfl, hm, dealsFor_readsM rfl hds (by omega)⟩

def ShareOk (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (j : ℕ) (sh : Share A) : Prop :=
  (s.out = none → sh = []) ∧ ∀ o ∈ s.out, .holds o ∈ x.mem ∧ c.readShare x.party o j = some sh ∧
    c.sharePass Faults.none o j sh = true ∧ (s.hd.kind = .sign → o.body.key.isSome = true)

theorem shareFor_ok {c : Ctx K A P} {x : Proc P A} {s : Sid P A} {j : ℕ} {sh : Share A}
    (h : c.shareFor Faults.none x s j = some sh) : ShareOk c x s j sh := by
  unfold Ctx.shareFor at h
  split at h
  · rename_i ho
    cases h
    exact ⟨fun _ => rfl, fun o h' => by simp [ho] at h'⟩
  · rename_i o ho
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
    simp only [none_apply, Bool.false_or, Bool.and_eq_true, Proc.has, decide_eq_true_eq, Bool.or_eq_true] at h2
    refine ⟨fun h' => by simp [ho] at h', fun o' h' => ?_⟩
    obtain rfl : o = o' := by simpa [ho] using h'
    exact ⟨h2.1.1, h1, h2.1.2, fun hk => h2.2.resolve_left fun h' => h' hk⟩

def FactOk (c : Ctx K A P) (x : Proc P A) : Fact P A → Prop
  | .ok t => c.mayApprove t = true
  | .joined s j sh => positionIn s.committee x.party = some j ∧ s.life j = some x.life ∧ .ok (.committee s.committee) ∈ x.mem ∧
      (s.hd.kind = .sign ∨ .ok (.committee s.hd.target) ∈ x.mem) ∧ Ctx.openOk Faults.none s = true ∧ ShareOk c x s j sh
  | .echoed e => ∃ s k, e.dec = some (s, k) ∧ (∃ j sh, .joined s j sh ∈ x.mem) ∧ EntryOk e ∧
      ∀ s' i m, e = .msg s' i m → ∃ key ∈ s.key, .ok (.msg key m) ∈ x.mem
  | .held e => .echoed e ∈ x.mem ∧ ∃ s k, e.dec = some (s, k) ∧ ∃ hs : List ℕ, hs.Nodup ∧ s.t ≤ hs.length ∧
      ∀ h ∈ hs, h ∈ s.members ∧ .got s h (.echo e) ∈ x.mem
  | .dealt s _ _ => ∃ j sh, .joined s j sh ∈ x.mem
  | .used s st run pub => (∃ j sh, .joined s j sh ∈ x.mem) ∧ HeldAt x s st pub ∧ RunOk c Faults.none s st run pub ∧
      ∀ y ∈ pub.vals, .opened s y.1 y.2 ∈ x.mem
  | .made s _ pay => (∃ j sh, .joined s j sh ∈ x.mem) ∧ ∀ e, pay = .echo e → .echoed e ∈ x.mem
  | .sent s l pay => .made s l pay ∈ x.mem
  | _ => True

theorem factOk_mono {c : Ctx K A P} {x x' : Proc P A} {y : Fact P A} (h : FactOk c x y)
    (hm : ∀ z ∈ x.mem, z ∈ x'.mem) (hp : x'.party = x.party) (hl : x'.life = x.life) : FactOk c x' y := by
  cases y with
  | ok t => exact h
  | joined s j sh =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨hp ▸ h1, hl ▸ h2, hm _ h3, h4.imp_right (hm _), h5, h6, fun o ho =>
      ⟨hm _ (h7 o ho).1, hp ▸ (h7 o ho).2.1, (h7 o ho).2.2⟩⟩
  | echoed e =>
    obtain ⟨s, k, h1, ⟨j, sh, h2⟩, h3, h4⟩ := h
    exact ⟨s, k, h1, ⟨j, sh, hm _ h2⟩, h3, fun s' i m he => (h4 s' i m he).imp fun o ho => ⟨ho.1, hm _ ho.2⟩⟩
  | held e =>
    obtain ⟨h1, s, k, h2, hs, h3, h4, h5⟩ := h
    exact ⟨hm _ h1, s, k, h2, hs, h3, h4, fun h' hh => ⟨(h5 h' hh).1, hm _ (h5 h' hh).2⟩⟩
  | dealt s keys H =>
    obtain ⟨j, sh, h1⟩ := h
    exact ⟨j, sh, hm _ h1⟩
  | used s st run pub =>
    obtain ⟨⟨j, sh, h0⟩, ⟨h1, h1', h2, h3⟩, h4, h5⟩ := h
    exact ⟨⟨j, sh, hm _ h0⟩, ⟨h1, fun i D hi => hm _ (h1' i D hi),
      fun e => ⟨(h2 e).1, fun i m hi => hm _ ((h2 e).2 i m hi)⟩, fun e => (h3 e).imp fun js hj => ⟨hj.1, hm _ hj.2⟩⟩,
      h4, fun y hy => hm _ (h5 y hy)⟩
  | made s l pay =>
    obtain ⟨⟨j, sh, h0⟩, h1⟩ := h
    exact ⟨⟨j, sh, hm _ h0⟩, fun e he => hm _ (h1 e he)⟩
  | sent s l pay => exact hm _ h
  | _ => trivial

structure Once (x : Proc P A) : Prop where
  joined : ∀ s j sh j' sh', .joined s j sh ∈ x.mem → .joined s j' sh' ∈ x.mem → j = j' ∧ sh = sh'
  echoed : ∀ e e', .echoed e ∈ x.mem → .echoed e' ∈ x.mem → e.dec = e'.dec → e = e'
  dealt : ∀ s keys H keys' H', .dealt s keys H ∈ x.mem → .dealt s keys' H' ∈ x.mem → H.b = H'.b →
    keys = keys' ∧ H = H'

abbrev Loc (c : Ctx K A P) (x : Proc P A) : Prop := (∀ y ∈ x.mem, FactOk c x y) ∧ Once x

abbrev OnceNew (x : Proc P A) (fs : List (Fact P A)) : Prop :=
  (∀ s j sh j' sh', .joined s j sh ∈ fs → .joined s j' sh' ∈ fs ++ x.mem → j = j' ∧ sh = sh') ∧
  (∀ e e', .echoed e ∈ fs → .echoed e' ∈ fs ++ x.mem → e.dec = e'.dec → e = e') ∧
  (∀ s keys H keys' H', .dealt s keys H ∈ fs → .dealt s keys' H' ∈ fs ++ x.mem → H.b = H'.b → keys = keys' ∧ H = H')

theorem once_add {x : Proc P A} {fs : List (Fact P A)} (h : Once x) (hn : OnceNew x fs) :
    Once { x with mem := fs ++ x.mem } where
  joined s j sh j' sh' h1 h2 := by
    rcases List.mem_append.1 h1 with h1 | h1
    · exact hn.1 s j sh j' sh' h1 h2
    · rcases List.mem_append.1 h2 with h2 | h2
      · obtain ⟨e1, e2⟩ := hn.1 s j' sh' j sh h2 (List.mem_append_right _ h1)
        exact ⟨e1.symm, e2.symm⟩
      · exact h.joined s j sh j' sh' h1 h2
  echoed e e' h1 h2 hd := by
    rcases List.mem_append.1 h1 with h1 | h1
    · exact hn.2.1 e e' h1 h2 hd
    · rcases List.mem_append.1 h2 with h2 | h2
      · exact (hn.2.1 e' e h2 (List.mem_append_right _ h1) hd.symm).symm
      · exact h.echoed e e' h1 h2 hd
  dealt s keys H keys' H' h1 h2 hb := by
    rcases List.mem_append.1 h1 with h1 | h1
    · exact hn.2.2 s keys H keys' H' h1 h2 hb
    · rcases List.mem_append.1 h2 with h2 | h2
      · obtain ⟨e1, e2⟩ := hn.2.2 s keys' H' keys H h2 (List.mem_append_right _ h1) hb.symm
        exact ⟨e1.symm, e2.symm⟩
      · exact h.dealt s keys H keys' H' h1 h2 hb

theorem take_new_ok {c : Ctx K A P} {F : Faults} {au : P → Signed P A → Bool} {x x' : Proc P A} {q : P}
    {m : Msg P A} : (∀ y ∈ c.take F au x q m, FactOk c x' y) ∧ OnceNew x (c.take F au x q m) := by
  refine ⟨fun y hy => ?_, fun _ _ _ _ _ h _ => ?_, fun _ _ h _ _ => ?_, fun _ _ _ _ _ h _ _ => ?_⟩
  · cases m with
    | frame fr => rcases takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl <;> trivial
    | give s j v =>
      rw [(Output.takeGive_mem hy).1]
      trivial
    | obj q b => cases hy
  all_goals simpa [factKind] using take_kinds _ h

theorem members_nodup (s : Sid P A) : s.members.Nodup := by
  unfold Sid.members Sid.positions
  exact List.Nodup.filter _ List.nodup_range'

theorem group_new_ok {c : Ctx K A P} {x : Proc P A} {L : List ℕ} {r : Res P A} (hG : GroupAdds c Faults.none x L r)
    (hL : ∀ n ∈ L, n ∉ [0, 2, 14, 15, 3, 107])
    (hd : ∀ s keys H, .dealt s keys H ∈ r.facts → (∃ y, c.live x s = some y) ∧ x.dealtHd s H.b = none ∧
      ∀ s' keys' H', .dealt s' keys' H' ∈ r.facts → s' = s ∧ keys' = keys ∧ H' = H) :
    (∀ y ∈ r.facts, FactOk c { x with mem := r.facts ++ x.mem } y) ∧ OnceNew x r.facts := by
  have hm : ∀ z ∈ x.mem, z ∈ r.facts ++ x.mem := fun _ h => List.mem_append_right _ h
  have no : ∀ {z}, z ∈ r.facts → factKind z ∈ [0, 2, 14, 15, 3, 107] → False := fun hz h => hL _ (hG.kinds _ hz) h
  refine ⟨fun z hz => ?_, fun _ _ _ _ _ h _ => (no h (by simp [factKind])).elim,
    fun _ _ h _ _ => (no h (by simp [factKind])).elim, fun s keys H keys' H' h1 h2 hb => ?_⟩
  · cases z with
    | dealt s keys H =>
      obtain ⟨⟨y, hy⟩, -⟩ := hd _ _ _ hz
      exact ⟨y.1, y.2, hm _ (live_some hy).2⟩
    | used s st run pub =>
      obtain ⟨⟨y, hy⟩, hg⟩ := hG.used _ _ _ _ hz
      exact factOk_mono (x := x) (y := .used s st run pub)
        ⟨⟨y.1, y.2, (live_some hy).2⟩, gate_held hg, (gate_runOk hg).1, (gate_runOk hg).2⟩ hm rfl rfl
    | made s l pay =>
      obtain ⟨y, hy⟩ := hG.made _ _ _ hz
      refine ⟨⟨y.1, y.2, hm _ (live_some hy).2⟩, fun e he => ?_⟩
      subst he
      exact (no hz (by simp [factKind, payKind])).elim
    | ok | joined | echoed | held | sent => exact (no hz (by simp [factKind])).elim
    | _ => trivial
  · obtain ⟨-, hnone, hone⟩ := hd _ _ _ h1
    rcases List.mem_append.1 h2 with h2 | h2
    · obtain ⟨-, rfl, rfl⟩ := hone _ _ _ h2
      exact ⟨rfl, rfl⟩
    · exact absurd h2 (dealtHd_none hnone hb.symm)

theorem act_new_ok {c : Ctx K A P} {au : P → Signed P A → Bool} {x : Proc P A} {b : Local P A}
    {r : Res P A} (hlog : ∀ w, ∀ e ∈ x.logs w, EntryOk e)
    (h : c.act Faults.none au x b = some r) :
    (∀ y ∈ r.facts, FactOk c { x with mem := r.facts ++ x.mem } y) ∧ OnceNew x r.facts := by
  have hm : ∀ z ∈ x.mem, z ∈ r.facts ++ x.mem := fun _ h => List.mem_append_right _ h
  cases b with
  | deal a =>
    refine group_new_ok (deal_adds h).1 (by cases a <;> simp [dealKinds]) fun s keys H hd => ?_
    obtain ⟨h1, h2, h3⟩ := deal_dealt h hd rfl
    exact ⟨h1, h2.resolve_left (by simp), h3⟩
  | arith a =>
    refine group_new_ok (calc_adds h).1 (by simp [calcKinds]) fun s keys H hd => ?_
    simpa [factKind, calcKinds] using (calc_adds h).1.kinds _ hd
  | attempts a =>
    refine group_new_ok (attempt_adds h).1 (by simp) fun s keys H hd => ?_
    simpa [factKind] using (attempt_adds h).1.kinds _ hd
  | out a =>
    refine group_new_ok (out_adds h) (by cases a <;> simp [outKinds]) fun s keys H hd => ?_
    have := (out_adds h).kinds _ hd
    cases a <;> simp [factKind, outKinds] at this
  | join s =>
    obtain ⟨j, sh, hj, hsh, hcur, hlife, happ, habove, rfl⟩ := actJoin_some h
    simp only [none_apply, Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hcur hlife happ habove
    simp only [Proc.approvesTask, Proc.has, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at happ
    obtain ⟨⟨h1, h2⟩, _⟩ := happ
    simp only [Ctx.current, Log.isOpen, Bool.and_eq_true, decide_eq_true_eq] at hcur
    unfold Ctx.aboveMark at habove
    refine ⟨fun y hy => ?_, ?_, by simp, by simp⟩
    · obtain rfl := List.mem_singleton.1 hy
      exact factOk_mono (x := x) (y := .joined s j sh)
        ⟨hj, hlife, h1, h2, hlog _ _ hcur.1.1, shareFor_ok hsh⟩ hm rfl rfl
    · intro s0 j0 sh0 j' sh' h1' h2'
      simp only [List.mem_singleton, Fact.joined.injEq] at h1'
      obtain ⟨rfl, rfl, rfl⟩ := h1'
      rcases List.mem_append.1 h2' with h2' | h2'
      · simp only [List.mem_singleton, Fact.joined.injEq] at h2'
        exact ⟨h2'.2.1.symm, h2'.2.2.symm⟩
      · have := List.all_eq_true.1 habove _ h2'
        simp at this
  | echo s k =>
    obtain ⟨y, e, hy, he, hnot, happ, rfl⟩ := actEcho_some h
    have hj := (live_some hy).2
    obtain ⟨hel, hed⟩ := decision_some he
    have hok : EntryOk e := hlog _ e hel
    have all : ∀ {z : Fact P A}, z ∈ Fact.echoed e :: toAll s y.1 (fun _ => Pay.echo e) →
        z = .echoed e ∨ z = .got s y.1 (.echo e) ∨ ∃ l, z = .made s l (.echo e) := by
      intro z hz
      rcases List.mem_cons.1 hz with hz | hz
      · exact .inl hz
      · obtain ⟨l, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mem_toAll hz
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨l, rfl⟩)
    refine ⟨fun z hz => ?_, fun _ _ _ _ _ h1 _ => by simpa using all h1, fun e0 e' h1 h2 hd => ?_,
      fun _ _ _ _ _ h1 _ _ => by simpa using all h1⟩
    · rcases all hz with rfl | rfl | ⟨l, rfl⟩
      · refine ⟨s, k, hed, ⟨y.1, y.2, hm _ hj⟩, hok, fun s' i m hm' => ?_⟩
        obtain ⟨o, ho, ho'⟩ := (happ s' i m hm').resolve_left (by simp)
        exact ⟨o, ho, hm _ ho'⟩
      · trivial
      · refine ⟨⟨y.1, y.2, hm _ hj⟩, fun e' he' => ?_⟩
        cases he'
        simp
    · obtain rfl : e0 = e := by simpa using all h1
      rcases List.mem_append.1 h2 with h2 | h2
      · exact (by simpa using all h2 : e' = e0).symm
      · exact absurd (hd.symm.trans hed) (hnot rfl e' h2)
  | hold s k =>
    obtain ⟨y, e, hy, he, hech, _, hq, rfl⟩ := actHold_some h
    obtain ⟨_, hed⟩ := decision_some he
    simp only [none_apply, Bool.false_eq_true, ite_false, false_or] at hq hech
    refine ⟨fun z hz => ?_, by simp, by simp, by simp⟩
    obtain rfl := List.mem_singleton.1 hz
    refine ⟨hm _ hech, s, k, hed, _, (members_nodup s).filter _, hq, fun h' hh => ?_⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hh
    exact ⟨h1, hm _ (by simpa [Proc.has] using h2)⟩
  | send s l pay =>
    obtain ⟨y, -, hmade, -, -, rfl⟩ := actSend_some h
    refine ⟨fun z hz => ?_, by simp, by simp, by simp⟩
    obtain rfl := List.mem_singleton.1 hz
    exact hm _ hmade

theorem loc_step {c : Ctx K A P} {act : Act P A} {s s' : State P A} (h : c.step Faults.none act s = some s')
    (hlogs : LogsOk s) (hs : ∀ x ∈ s.procs, Loc c x) : ∀ x' ∈ s'.procs, Loc c x' := by
  intro x' hx'
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : s.procs[a]? with
  | none =>
    have hm := (step_new h hn ha).2.2.1
    exact ⟨by simp [hm], ⟨by simp [hm], by simp [hm], by simp [hm]⟩⟩
  | some x =>
    have hL := hs x (List.mem_of_getElem? hn)
    have hlog := hlogs x (List.mem_of_getElem? hn)
    rcases step_row h hn ha with rfl | ⟨_, _, rfl⟩ | ⟨_, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact hL
    · exact ⟨fun y hy => factOk_mono (hL.1 y hy) (fun _ h => h) rfl rfl, ⟨hL.2.1, hL.2.2, hL.2.3⟩⟩
    · have key : (∀ y ∈ fs, FactOk c { x with mem := fs ++ x.mem } y) ∧ OnceNew x fs := by
        cases act with
        | approve a0 t =>
          obtain ⟨_, hm, rfl⟩ := hA
          refine ⟨fun y hy => ?_, by simp, by simp, by simp⟩
          obtain rfl := List.mem_singleton.1 hy
          rw [Ctx.looseCommittee_none] at hm
          exact hm
        | loc a0 b =>
          obtain ⟨_, r, hr, rfl⟩ := hA
          exact act_new_ok hlog hr
        | arrive a0 idx =>
          obtain ⟨_, m, _, _, rfl⟩ := hA
          exact take_new_ok
        | inject a0 q m =>
          obtain ⟨_, _, rfl⟩ := hA
          exact take_new_ok
        | start => exact hA.elim
        | stop => exact hA.elim
        | read => exact hA.elim
      refine ⟨fun y hy => ?_, once_add hL.2 key.2⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact key.1 y hy
      · exact factOk_mono (hL.1 y hy) (fun _ h => List.mem_append_right _ h) rfl rfl
    · exact ⟨fun y hy => factOk_mono (hL.1 y hy) (fun _ h => h) rfl rfl, ⟨hL.2.1, hL.2.2, hL.2.3⟩⟩

theorem loc_reach (c : Ctx K A P) : ∀ σ, c.Reachable Faults.none σ → ∀ x ∈ σ.procs, Loc c x :=
  reach_induct_with c Faults.none (logsOk_reach c) (fun x hx => by simp [State.init] at hx)
    fun _ _ _ _ hl _ hs h => loc_step h hl hs

def NetOk (x : Proc P A) : P × Msg P A → Prop
  | (q, .frame fr) => (∃ sh, .joined fr.sid fr.src sh ∈ x.mem) ∧ fr.srcLife = x.life ∧
      fr.sid.party fr.dst = some q ∧ (fr.pay = .hello ∨ .sent fr.sid fr.dst fr.pay ∈ x.mem)
  | (q, .give s j _) => (∃ pub, .used s .give 1 pub ∈ x.mem) ∧ s.party' j = some q
  | (_, .obj q' b) => q' = x.party ∧ .obj x.party b ∈ x.mem

theorem netOk_mono {x x' : Proc P A} {m : P × Msg P A} (h : NetOk x m) (hl : Later x x') : NetOk x' m := by
  obtain ⟨q, m⟩ := m
  cases m with
  | frame fr =>
    obtain ⟨⟨sh, h1⟩, h2, h3, h4⟩ := h
    exact ⟨⟨sh, hl.mem _ h1⟩, h2.trans hl.life.symm, h3, h4.imp_right (hl.mem _)⟩
  | give s j v =>
    obtain ⟨⟨pub, h1⟩, h2⟩ := h
    exact ⟨⟨pub, hl.mem _ h1⟩, h2⟩
  | obj q' b =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1.trans hl.party.symm, by rw [hl.party]; exact hl.mem _ h2⟩

theorem post_netOk {c : Ctx K A P} {au : P → Signed P A → Bool} {x : Proc P A} {b : Local P A} {r : Res P A}
    (hL : Loc c { x with mem := r.facts ++ x.mem }) (h : c.act Faults.none au x b = some r)
    {p : P × Msg P A} (hm : p ∈ r.posts) : NetOk { x with mem := r.facts ++ x.mem } p := by
  obtain ⟨q, m⟩ := p
  cases m with
  | frame fr =>
    obtain ⟨⟨sh, hj⟩, hsl, _, hq, hpay⟩ := act_post_frame h hm
    obtain ⟨_, hlife, _⟩ := hL.1 _ hj
    refine ⟨⟨sh, hj⟩, ?_, hq, hpay.imp_right (List.mem_append_left _)⟩
    rw [hsl, hlife]
    rfl
  | give s j v =>
    obtain ⟨pub, hu, hq⟩ := act_post_give h hm
    exact ⟨⟨pub, List.mem_append_left _ hu⟩, hq⟩
  | obj q' b' =>
    obtain ⟨rfl, ho⟩ := act_post_obj h hm
    exact ⟨rfl, List.mem_append_left _ ho⟩

def NetInv (σ : State P A) : Prop := ∀ y ∈ σ.net, ∃ x, σ.procs[y.pid]? = some x ∧ x.party = y.p ∧ NetOk x y.x

theorem net_reach (c : Ctx K A P) : ∀ σ, c.Reachable Faults.none σ → NetInv σ := by
  refine reach_induct_with c Faults.none (I := fun σ => ∀ x ∈ σ.procs, Loc c x) (loc_reach c)
    (fun y hy => by simp [State.init] at hy) ?_
  intro s s' act _ _ hL' hs h y hy
  obtain ⟨l, hl, hnew⟩ := net_origin h
  rw [hl] at hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨x, hx, hp, hok⟩ := hs y hy
    obtain ⟨x', hx', hlat⟩ := step_later h hx
    exact ⟨x', hx', hlat.party.trans hp, netOk_mono hok hlat⟩
  · obtain ⟨b, x, r, rfl, hx, hr, hp, hm⟩ := hnew y hy
    obtain ⟨x0, r0, hx0, hr0, rfl⟩ := step_loc h
    rw [hx] at hx0
    cases hx0
    rw [hr] at hr0
    cases hr0
    have hs' := add_self (s := s) r hx
    exact ⟨_, hs', hp.symm, post_netOk (hL' _ (List.mem_of_getElem? hs')) hr hm⟩

def GotFrom (c : Ctx K A P) (σ : State P A) : Prop :=
  ∀ x ∈ σ.procs, ∀ s h pay, .got s h pay ∈ x.mem →
    (∃ sh, .joined s h sh ∈ x.mem) ∨ (∃ q, s.party h = some q ∧ c.cor q = true) ∨
    ∃ z ∈ σ.procs, s.party h = some z.party ∧ (∃ sh, .joined s h sh ∈ z.mem) ∧
      (pay = .hello ∨ ∃ l sh, .joined s l sh ∈ x.mem ∧ .sent s l pay ∈ z.mem)

theorem gotFrom_reach (c : Ctx K A P) : ∀ σ, c.Reachable Faults.none σ → GotFrom c σ := by
  refine reach_induct_with c Faults.none (I := NetInv) (net_reach c) (fun x hx => by simp [State.init] at hx) ?_
  intro s s' act _ hnet _ hs h x' hx' s0 h0 pay hg
  have later : ∀ {z : Proc P A}, z ∈ s.procs → ∃ z' ∈ s'.procs, Later z z' := by
    intro z hz
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hz
    obtain ⟨z', hz', hl⟩ := step_later h hb
    exact ⟨z', List.mem_of_getElem? hz', hl⟩
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  rcases mem_origin h ha hg with ⟨x, hx, hg⟩ | ⟨x, fs, hx, hA, hg⟩
  · obtain ⟨x1, hx1, hl⟩ := step_later h hx
    rw [ha] at hx1
    cases hx1
    rcases hs x (List.mem_of_getElem? hx) s0 h0 pay hg with ⟨sh, hj⟩ | hc | ⟨z, hz, hp, ⟨sh, hj⟩, hpay⟩
    · exact Or.inl ⟨sh, hl.mem _ hj⟩
    · exact Or.inr (Or.inl hc)
    · obtain ⟨z', hz', hlz⟩ := later hz
      exact Or.inr (Or.inr ⟨z', hz', by rw [hlz.party]; exact hp, ⟨sh, hlz.mem _ hj⟩,
        hpay.imp_right fun ⟨l, sh', hl1, hl2⟩ => ⟨l, sh', hl.mem _ hl1, hlz.mem _ hl2⟩⟩)
  · have hx0 := (running_some.1 hx).1
    obtain ⟨x1, hx1, hl⟩ := step_later h hx0
    rw [ha] at hx1
    cases hx1
    cases act with
    | loc a0 b =>
      obtain ⟨_, r, hr, rfl⟩ := hA
      obtain ⟨y, hy, rfl⟩ := act_got_own hr hg
      exact Or.inl ⟨y.2, hl.mem _ (live_some hy).2⟩
    | arrive a0 idx =>
      obtain ⟨_, m, hm, hmx, rfl⟩ := hA
      obtain ⟨fr, hfr, rfl, rfl, rfl, ⟨y, hy, hyd, _⟩, hq, _⟩ := take_got hg
      simp only [none_apply, Bool.false_or, decide_eq_true_eq] at hq
      obtain ⟨z, hz, hzp, hok⟩ := hnet m (List.mem_of_getElem? hm)
      have hmx2 : m.x = (x.party, .frame fr) := Prod.ext hmx hfr
      rw [hmx2] at hok
      obtain ⟨⟨sh, hj⟩, _, _, hpay⟩ := hok
      obtain ⟨z', hz', hlz⟩ := later (List.mem_of_getElem? hz)
      refine Or.inr (Or.inr ⟨z', hz', by rw [hlz.party, hzp]; exact hq, ⟨sh, hlz.mem _ hj⟩, ?_⟩)
      exact hpay.imp_right fun hs' => ⟨fr.dst, y.2, hyd ▸ hl.mem _ (live_some hy).2, hlz.mem _ hs'⟩
    | inject a0 q m =>
      obtain ⟨_, hq, rfl⟩ := hA
      obtain ⟨fr, rfl, rfl, rfl, rfl, _, hp, _⟩ := take_got hg
      simp only [none_apply, Bool.false_or, decide_eq_true_eq] at hp
      simp only [none_apply, Bool.false_or] at hq
      exact Or.inr (Or.inl ⟨q, hp, hq⟩)
    | approve a0 t =>
      obtain ⟨_, _, rfl⟩ := hA
      simp at hg
    | start => exact hA.elim
    | stop => exact hA.elim
    | read => exact hA.elim

theorem committeeOk_spec {c : Ctx K A P} {r : Committee P} (h : c.committeeOk r = true) :
    r.ps.Nodup ∧ (3 ≤ r.n ∧ r.n ≤ 128) ∧ (1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.t ∧ r.t ≤ r.n) ∧ 2 * r.n ≤ c.I.N ∧
      r.ps.countP c.cor ≤ r.f := by
  simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, by rw [List.countP_eq_length_filter]; exact h5⟩

theorem openOk_spec {s : Sid P A} (h : Ctx.openOk Faults.none s = true) :
    ((s.hd.kind = .keygen ↔ s.src = []) ∧ (s.hd.kind = .sign → s.hd.target = .empty)) ∧ s.hd.lives.length = s.n ∧
      s.t ≤ s.m ∧ s.m ≤ s.t + s.a := by
  simp only [Ctx.openOk, none_apply, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2, h.1.2, h.2⟩

theorem countP_range_getElem? (r : List P) (g : P → Bool) :
    (List.range r.length).countP (fun i => (r[i]?).any g) = r.countP g := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [Function.comp_def, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.any_some]
    rw [ih, List.countP_cons]

theorem corrupt_places (c : Ctx K A P) (r : Committee P) :
    (List.range' 1 r.n).countP (fun h => (r.party h).any c.cor) = r.ps.countP c.cor := by
  unfold Committee.n
  rw [List.range'_eq_map_range, List.countP_map]
  simp only [Function.comp_def, Committee.party, Nat.add_sub_cancel_left]
  rw [← countP_range_getElem? r.ps c.cor]
  refine List.countP_congr fun i _ => ?_
  simp

theorem corrupt_positions (c : Ctx K A P) (s : Sid P A) :
    s.positions.countP (fun h => (s.party h).any c.cor) = s.committee.ps.countP c.cor :=
  corrupt_places c s.committee

theorem party_of_position {r : Committee P} {h : ℕ} (hh : h ∈ List.range' 1 r.n) : ∃ p, r.party h = some p := by
  rw [List.mem_range'_1] at hh
  unfold Committee.n at hh
  exact ⟨r.ps[h - 1]'(by omega), by unfold Committee.party; rw [if_neg (by omega)]; exact List.getElem?_eq_getElem _⟩

theorem honest_of_position {c : Ctx K A P} {s : Sid P A} {h : ℕ} (hh : h ∈ s.positions)
    (hc : (s.party h).any c.cor = false) : c.honest s h = true := by
  obtain ⟨p, hp⟩ := party_of_position (r := s.committee) hh
  unfold Ctx.honest
  unfold Sid.party at hc ⊢
  rw [hp] at hc ⊢
  simpa using hc

theorem corrupt_members {c : Ctx K A P} {s : Sid P A} (hr : c.committeeOk s.committee = true) {hs : List ℕ}
    (h1 : hs.Nodup) (h2 : ∀ h ∈ hs, h ∈ s.members) : hs.countP (fun h => (s.party h).any c.cor) ≤ s.f := by
  have hle := Alg.countP_le_of_subset (fun h => (s.party h).any c.cor) h1
    (fun h hh => (List.mem_filter.1 (h2 h hh)).1)
  rw [corrupt_positions] at hle
  exact hle.trans (committeeOk_spec hr).2.2.2.2

theorem quorum_honest {c : Ctx K A P} {s : Sid P A} (hr : c.committeeOk s.committee = true)
    (ho : Ctx.openOk Faults.none s = true) {hs hs' : List ℕ}
    (h1 : hs.Nodup) (h2 : ∀ h ∈ hs, h ∈ s.members) (h3 : s.t ≤ hs.length)
    (h1' : hs'.Nodup) (h2' : ∀ h ∈ hs', h ∈ s.members) (h3' : s.t ≤ hs'.length) :
    ∃ h, h ∈ hs ∧ h ∈ hs' ∧ c.honest s h = true := by
  obtain ⟨h, ha, hb, hg⟩ := quorum_inter_good (t := s.t) (f := s.f) (fun h => (s.party h).any c.cor)
    (s.committee.overlap (committeeOk_spec hr).2.2.1.2.1 (openOk_spec ho).2.2.2) (members_nodup s)
    (corrupt_members hr (members_nodup s) fun _ h => h) h1 h2 h3 h1' h2' h3'
  exact ⟨h, ha, hb, honest_of_position (List.mem_filter.1 (h2 h ha)).1 hg⟩

theorem honest_count {c : Ctx K A P} {s : Sid P A} (hr : c.committeeOk s.committee = true) {hs : List ℕ}
    (h1 : hs.Nodup) (h2 : ∀ h ∈ hs, h ∈ s.members) : hs.length - s.f ≤ (hs.filter (c.honest s)).length := by
  have hle := corrupt_members hr h1 h2
  have hsplit : hs.length = hs.countP (fun h => (s.party h).any c.cor) +
      hs.countP (fun h => !((s.party h).any c.cor)) := by
    simpa using List.length_eq_countP_add_countP (fun h => (s.party h).any c.cor) (l := hs)
  have hsub : hs.countP (fun h => !((s.party h).any c.cor)) ≤ (hs.filter (c.honest s)).length := by
    rw [← List.countP_eq_length_filter]
    exact List.countP_mono_left fun h hh hc => honest_of_position (List.mem_filter.1 (h2 h hh)).1 (by simpa using hc)
  omega

end Basic

end Gyre.Async
