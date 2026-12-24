import Gyre.Async.Proof.Model.BasicAct
import Gyre.Async.Proof.Model.DealingStep
import Gyre.Async.Proof.Runs.RunDef
set_option linter.unusedSectionVars false
namespace Gyre.Async.Digests.Once
open Gyre.Async.JoinRun Gyre.Async.Basic Classical
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {c : Ctx K A P} {σ : State P A} {x : Proc P A}
def Read : Fact P A → Prop
  | .dealt .. | .said _ | .echoed _ | .first .. => True | .made _ _ y => PayOfDeal y | _ => False
def Kind (x : Proc P A) (fs : List (Fact P A)) : Prop := (∀ z ∈ fs, ¬ Read z) ∨
  (∃ s ks H, x.dealtHd s H.b = none ∧ ∀ z ∈ fs, Read z → z = .dealt s ks H ∨ (∃ l G k it, z = .made s l (.deal G k it)) ∨
    ∃ j sh, z = .first s j H ∧ .joined s j sh ∈ x.mem) ∨
  (∀ z ∈ fs, Read z → ∃ s i H, z = .first s i H ∧ (s.party i).isSome) ∨
  (∃ st : Stmt P A, st.count = ((x.lastSaid st.sid st.b).map (·.count)).getD 0 + 1 ∧ (∃ r, fs = .said st :: r) ∧
    ∀ z ∈ fs, Read z → z = .said st ∨ ∃ l, z = .made st.sid l (.stmt st)) ∨
  ∃ s k e, e.dec = some (s, k) ∧ (∀ e', .echoed e' ∈ x.mem → e'.dec ≠ some (s, k)) ∧ .echoed e ∈ fs ∧
    ∀ z ∈ fs, Read z → z = .echoed e ∨ ∃ l, z = .made s l (.echo e)
theorem toPosition_not {s : Sid P A} {j l y} (h : ¬ PayOfDeal y) : ¬ Read (toPosition s j l y) := by
  unfold toPosition; split <;> simp [Read, h]
theorem kind_act {au b r} (h : c.act .none au x b = some r) : Kind x r.facts := by
  cases b with
  | deal a =>
    cases a <;> simp only [Ctx.act, Ctx.actDealing] at h
    case deal s b ks N =>
      simp only [Ctx.actDeal, Option.bind_eq_some_iff] at h
      obtain ⟨y, hy, prev, hp, h⟩ := h
      obtain ⟨h1, rfl⟩ := ite_some h
      simp only [none_apply, Bool.false_or, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
        Option.isNone_iff_eq_none, decide_eq_true_eq] at h1
      have hb : prev.length + 1 = b := by have := (Dealing.prevFor_spec hp).1; have := h1.2; omega
      refine .inr (.inl ⟨s, ks, (c.asDealer .none).mkHeader s y.1 prev N ks y.2, ?_, fun z hz hr => ?_⟩)
      · exact (congrArg (x.dealtHd s) hb).trans h1.1.1.1.1
      · simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hz
        rcases hz with (rfl | rfl | rfl | rfl) | ⟨l, -, rfl⟩
        exacts [.inl rfl, .inr (.inr ⟨_, y.2, rfl, Dealing.joinedAt_mem (by
          unfold Ctx.live at hy; split at hy; exacts [hy, nomatch hy])⟩), hr.elim, hr.elim, .inr (.inl ⟨_, _, _, _, rfl⟩)]
    case good s i H =>
      simp only [Ctx.actGood, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, pay, -, h⟩ := h
      split at h
      · obtain ⟨-, rfl⟩ := ite_some h; exact .inl (by simp [Ctx.goodFacts, Read])
      · cases h
    case state s b l u =>
      simp only [Ctx.actState, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, h⟩ := h
      obtain ⟨-, rfl⟩ := ite_some h
      refine .inr (.inr (.inr (.inl ⟨_, rfl, ⟨_, rfl⟩, fun z hz hr => ?_⟩)))
      rcases List.mem_cons.1 hz with rfl | hz
      · exact .inl rfl
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz
      split at hr
      · exact hr.elim
      · rename_i e; exact .inr ⟨l, if_neg e⟩
    case ask s b i =>
      simp only [Ctx.actAsk, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, h⟩ := h
      obtain ⟨-, rfl⟩ := ite_some h
      exact .inl (by simpa using toPosition_not id)
    case answer s b i =>
      simp only [Ctx.actAnswer, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, pay, -, h⟩ := h
      split at h
      · obtain ⟨-, rfl⟩ := ite_some h; exact .inl (by simpa using toPosition_not id)
      · cases h
    case forward s b i l =>
      simp only [Ctx.actForward, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, pay, -, h⟩ := h
      split at h
      · obtain ⟨lf, -, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨-, rfl⟩ := ite_some h; exact .inl (by simpa using toPosition_not id)
      · cases h
    case rebuild s b i hs =>
      simp only [Ctx.actRebuild, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, q, -, h⟩ := h
      have n {fs : List (Fact P A)} {f : ℕ → Fact P A} {L : List ℕ} (h1 : ∀ z ∈ fs, ¬ Read z) (h2 : ∀ l, ¬ Read (f l)) :
          ∀ z ∈ fs ++ L.map f, ¬ Read z := by simp only [List.mem_append, List.mem_map]; grind
      split_ifs at h <;> cases h
      · exact .inl (n (by simp [Read]) fun _ => toPosition_not id)
      · exact .inl (by simp [Read])
      · exact .inl (n (fs := [_]) (by simp [Read]) fun _ => toPosition_not id)
    case confirm s b i l =>
      simp only [Ctx.actConfirm, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, q, -, lvs, -, h⟩ := h
      obtain ⟨-, rfl⟩ := ite_some h
      exact .inl (by simp [Read])
    case help s b i =>
      simp only [Ctx.actHelp, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, q, -, g, -, h⟩ := h
      obtain ⟨-, rfl⟩ := ite_some h
      refine .inl fun z hz => ?_
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz
      exact toPosition_not id
    case relay s b i l hs =>
      simp only [Ctx.actRelay, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, q, -, h⟩ := h
      obtain ⟨-, rfl⟩ := ite_some h
      exact .inl (by simpa using toPosition_not id)
    case helped s b i hs =>
      simp only [Ctx.actHelped, Option.bind_eq_some_iff] at h
      obtain ⟨y, -, H, -, h⟩ := h
      obtain ⟨-, rfl⟩ := ite_some h
      exact .inl (by simp [Read])
  | arith a =>
    obtain ⟨y, -, hA⟩ := Calc.adds (au := au) h
    refine .inl fun z hz hr => ?_
    have := hA.arith z hz
    cases z <;> first | exact hr | exact this | (rename_i y; cases y <;> first | exact hr | exact this)
  | attempts a =>
    cases a
    simp only [Ctx.act, Ctx.actAttempt, Ctx.actResult, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h
    exact .inl (by simp [Read])
  | out a =>
    refine .inl fun z hz hr => ?_
    have := (Output.actOut_adds h).1 z hz
    cases z <;> first | exact hr | exact this
  | join s =>
    simp only [Ctx.act, Ctx.actJoin, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    exact .inl (by simp [Read])
  | echo s k =>
    simp only [Ctx.act, Ctx.actEcho, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, e, he, h⟩ := h
    obtain ⟨h1, rfl⟩ := ite_some h
    refine .inr (.inr (.inr (.inr ⟨s, k, e, by simpa using List.find?_some he, fun e' h' d => ?_, .head _, fun z hz hr => ?_⟩)))
    · simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h1
      exact h1.1 _ h' (by simpa using d)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inl rfl
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz
    split at hr
    · exact hr.elim
    · rename_i e; exact .inr ⟨l, if_neg e⟩
  | hold s k =>
    simp only [Ctx.act, Ctx.actHold, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    exact .inl (by simp [Read])
  | send s l y =>
    simp only [Ctx.act, Ctx.actSend, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    exact .inl (by simp [Read])
theorem kind_take {au q m} : Kind x (c.take .none au x q m) := .inr <| .inr <| .inl fun z hz hr => by
  cases m with
  | frame fr =>
    rcases Dealing.takeFrame_mem hz with rfl | ⟨_, _, rfl, -, -, e, -⟩
    exacts [hr.elim, ⟨_, _, _, rfl, by simp [e]⟩]
  | give s j v =>
    simp only [Ctx.take, Ctx.takeGive] at hz
    split_ifs at hz <;> simp at hz; subst hz; exact hr.elim
  | obj => cases hz
structure Inv (x : Proc P A) : Prop where
  dealt : ∀ s ks H ks' H', .dealt s ks H ∈ x.mem → .dealt s ks' H' ∈ x.mem → H.b = H'.b → ks = ks' ∧ H = H'
  said : ∀ st st', .said st ∈ x.mem → .said st' ∈ x.mem → st.sid = st'.sid → st.b = st'.b → st.count = st'.count → st = st'
  last : ∀ st, .said st ∈ x.mem → st.count ≤ ((x.lastSaid st.sid st.b).map (·.count)).getD 0
  echoed : ∀ e e', .echoed e ∈ x.mem → .echoed e' ∈ x.mem → e.dec = e'.dec → e = e'
  stmt : ∀ s l st, .made s l (.stmt st) ∈ x.mem → .said st ∈ x.mem ∧ st.sid = s
  echo : ∀ s l s' b D, .made s l (.echo (.deal s' b D)) ∈ x.mem → .echoed (.deal s' b D) ∈ x.mem ∧ s' = s
  first : ∀ s i H, .first s i H ∈ x.mem → (s.party i).isSome ∨ ∃ sh, .joined s i sh ∈ x.mem
theorem last_skip {fs} (h : ∀ st, .said st ∉ fs) (s b) : Proc.lastSaid { x with mem := fs ++ x.mem } s b = x.lastSaid s b := by
  simp only [Proc.lastSaid, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 fun z hz => by cases z <;> first | rfl | exact (h _ hz).elim]; rfl
theorem inv_add {fs} (I : Inv x) (h : Kind x fs) : Inv { x with mem := fs ++ x.mem } := by
  have none_dealt {s ks H b} (e : x.dealtHd s b = none) (m : Fact.dealt s ks H ∈ x.mem) : H.b ≠ b := fun d => by
    simp only [Proc.dealtHd, Proc.dealtAt, Option.map_eq_none_iff, List.findSome?_eq_none_iff] at e
    simpa [d] using e _ m
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := I
  rcases h with h | ⟨s, ks, H, h0, h⟩ | h | ⟨st, h0, ⟨r, hr⟩, h⟩ | ⟨s, k, e, h0, h1, h2, h⟩
  · have l := last_skip (x := x) fun st m => h _ m trivial
    constructor <;> simp only [List.mem_append, l] <;> grind [Read, PayOfDeal, IsDeal]
  · have l := last_skip (x := x) (fs := fs) fun st m => by have := h _ m trivial; grind
    have := fun ks' H' => @none_dealt s ks' H' _ h0
    constructor <;> simp only [List.mem_append, l] <;> grind [Read, PayOfDeal, IsDeal]
  · have l := last_skip (x := x) (fs := fs) fun st m => by have := h _ m trivial; grind
    constructor <;> simp only [List.mem_append, l] <;> grind [Read, PayOfDeal, IsDeal]
  · have l (s b) : Proc.lastSaid { x with mem := fs ++ x.mem } s b =
        if st.sid = s ∧ st.b = b then some st else x.lastSaid s b := by
      split_ifs with e
      · simp [Proc.lastSaid, hr, e]
      · simp only [Proc.lastSaid, List.findSome?_append]
        rw [List.findSome?_eq_none_iff.2 fun z hz => by
          cases z <;> try rfl
          rcases h _ hz trivial with d | ⟨_, d⟩ <;> cases d
          exact if_neg e]; rfl
    have m : Fact.said st ∈ fs := hr ▸ .head _
    constructor <;> simp only [List.mem_append, l] <;> grind [Read, PayOfDeal, IsDeal]
  · have l := last_skip (x := x) (fs := fs) fun st m => by have := h _ m trivial; grind
    constructor <;> simp only [List.mem_append, l] <;> grind [Read, PayOfDeal, IsDeal, Entry.dec]
theorem inv_reach : ∀ σ, c.Reachable .none σ → ∀ x ∈ σ.procs, Inv x := by
  refine reach_induct c .none (fun x hx => nomatch hx) fun σ σ' act _ ih hs x' hx' => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : σ.procs[i]? with
  | none => constructor <;> simp [(step_new hs hn hi).2.2.1]
  | some x =>
    have old := ih x (List.mem_of_getElem? hn)
    rcases step_row hs hn hi with rfl | ⟨_, _, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact old
    · exact ⟨old.1, old.2, old.3, old.4, old.5, old.6, old.7⟩
    · refine inv_add old ?_
      cases act <;> simp only [Adds] at hA
      · rw [hA.2.2]; exact .inl (by simp [Read])
      · obtain ⟨-, r, h, rfl⟩ := hA; exact kind_act h
      · obtain ⟨-, m, -, -, rfl⟩ := hA; exact kind_take
      · rw [hA.2.2]; exact kind_take
    · exact ⟨old.1, old.2, old.3, old.4, old.5, old.6, old.7⟩
theorem mem_roots {s : Sid P A} {i prev N ks sh r} {lf : Leaf P A} (hr : r ∈ (c.mkHeader s i prev N ks sh).roots)
    (h : lf ∈ r) : lf.sid = s ∧ lf.b = prev.length + 1 ∧ lf.i = i ∧ (lf.part = c.evalAt s.f (Ctx.keyOf ks lf.l) lf.h ∨
      lf.h = 0 ∧ lf.part = (Ctx.keyOf ks lf.l).headD 0 ∨ lf.h = s.n + 1 ∧ lf.part = 0) := by
  rw [Dealing.roots_mkHeader] at hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    split at h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨z, -, rfl⟩ := List.mem_map.1 h
        exact ⟨rfl, rfl, rfl, .inl rfl⟩
      · rw [List.mem_singleton.1 h]
        exact ⟨rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
    · cases h
  · rw [List.mem_singleton.1 hr] at h
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    split <;> exact ⟨rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩
end Gyre.Async.Digests.Once
