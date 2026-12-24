import Gyre.Async.Witness.Chance.OnceDef
import Gyre.Async.Witness.Digests.Once
set_option linter.unusedSectionVars false
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {c : Ctx K A P} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A} {s : Sid P A}

theorem fresh_deal {b ks N} (h : c.actDeal .none x s b ks N = some r) : Fresh x r.facts := by
  simp only [Ctx.actDeal, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, prev, hp, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at t
  have hb : prev.length + 1 = b := by have := (Dealing.prevFor_spec hp).1; have := t.2; omega
  refine fresh_of (fun l => .deal ((c.asDealer .none).mkHeader s y.1 prev N ks y.2) (Ctx.keyOf ks l)
      ((c.asDealer .none).mkItem s y.1 prev N ks y.2 l)) (List.mem_append_left _ (.head _)) (fun s' l w hw => ?_)
    (fun _ => ⟨rfl, rfl, rfl⟩) fun _ z hz hm => ?_
  · simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, List.not_mem_nil, false_or] at hw
    obtain ⟨l', -, e⟩ := hw
    cases e
    exact ⟨rfl, rfl⟩
  · cases z <;> simp only [Mark, Pay.name] at hm <;> first | omega | skip
    obtain ⟨-, rfl, e⟩ := hm
    exact dealtHd_none t.1.1.1.1 (e.trans hb) hz
theorem fresh_state (I : Once.Inv x) {b l u} (h : c.actState .none au x s b l u = some r) : Fresh x r.facts := by
  simp only [Ctx.actState, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, h⟩ := h
  obtain ⟨-, rfl⟩ := ite_some h
  refine fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ z hz hm => ?_
  cases z <;> simp only [Mark, Pay.name] at hm <;> first | omega | skip
  obtain ⟨-, rfl, rfl, e⟩ := hm
  have := I.last _ hz
  omega
theorem fresh_ask {b i} (h : c.actAsk .none au x s b i = some r) : Fresh x r.facts := by
  simp only [Ctx.actAsk, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, H, hH, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
  refine fresh_self _ (17, none, b, 0) ?_ (by simp) fun s' l w hw =>
    let ⟨e1, e2, e3, e4⟩ := made_toPosition hw; ⟨e1, e2, e3, e4 ▸ t.2⟩
  simp only [Pay.name, (Dealing.firstHd_mem hH).2]
theorem fresh_answer {b i} (h : c.actAnswer .none au x s b i = some r) : Fresh x r.facts := by
  simp only [Ctx.actAnswer, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, H, -, pay, -, h⟩ := h
  split at h
  · obtain ⟨t, rfl⟩ := ite_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
    exact fresh_self _ (18, none, b, 0) rfl (by simp) fun s' l w hw =>
      let ⟨e1, e2, e3, e4⟩ := made_toPosition hw; ⟨e1, e2, e3, e4 ▸ t.2⟩
  · cases h
theorem fresh_forward {b i l} (h : c.actForward .none x s b i l = some r) : Fresh x r.facts := by
  simp only [Ctx.actForward, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, H, hH, pay, -, h⟩ := h
  split at h
  · obtain ⟨lf, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, rfl⟩ := ite_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
    refine fresh_self (.forward i H lf) (3, none, b, i) ?_ (by simp) fun s' l w hw =>
      let ⟨e1, e2, e3, e4⟩ := made_toPosition hw; ⟨e1, e2, e3, e4 ▸ t.2⟩
    simp only [Pay.name, (Dealing.firstHd_mem hH).2]
  · cases h
theorem made_toSome {j : ℕ} {ls : List ℕ} {pay : ℕ → Pay P A} {s' l y}
    (h : Fact.made s' l y ∈ ls.map fun k => toPosition s j k (pay k)) : s' = s ∧ y = pay l ∧ l ≠ j ∧ l ∈ ls := by
  obtain ⟨k, hk, e⟩ := List.mem_map.1 h
  obtain ⟨e1, e2, e3, rfl⟩ := made_toPosition (List.mem_singleton.2 e.symm)
  exact ⟨e1, e2, e3, hk⟩
theorem fresh_rebuild {b i hs} (h : c.actRebuild .none x s b i hs = some r) : Fresh x r.facts := by
  simp only [Ctx.actRebuild, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, H, -, q, -, h⟩ := h
  split at h
  · rename_i t
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at t
    split at h <;> cases h
    · exact fresh_none (by simp)
    · exact fresh_self (j := y.1) (s := s) _ (5, none, b, i) rfl (by simp) fun s' l w hw =>
        let ⟨e1, e2, e3, e4⟩ := made_toSome ((List.mem_cons.1 hw).resolve_left nofun)
        ⟨e1, e2, e3, t.2 _ (List.mem_filter.1 e4).1⟩
  · cases h
theorem fresh_help {b i} (h : c.actHelp .none x s b i = some r) : Fresh x r.facts := by
  simp only [Ctx.actHelp, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, H, -, q, -, g, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at t
  exact fresh_each (j := y.1) (s := s) (fun r => .help i b (g.1.headD 0) (c.mkLeaf s i H.prev H.N y.1 g.1 g.2 r))
    (6, none, b, i) (fun _ => rfl) (by simp) fun s' l w hw =>
      let ⟨e1, e2, e3, e4⟩ := made_toSome hw; ⟨e1, e2, e3, t.2 _ (List.mem_filter.1 e4).1⟩
theorem fresh_relay {b i l hs} (h : c.actRelay .none x s b i l hs = some r) : Fresh x r.facts := by
  simp only [Ctx.actRelay, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, H, -, q, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
  exact fresh_self _ (23, none, b, i) rfl (by simp) fun s' l w hw =>
    let ⟨e1, e2, e3, e4⟩ := made_toPosition hw; ⟨e1, e2, e3, e4 ▸ t.2⟩
theorem fresh_echo {k} (h : c.actEcho .none x s k = some r) : Fresh x r.facts := by
  obtain ⟨y, e, -, he, once, -, rfl⟩ := actEcho_some h
  have hd := (decision_some he).2
  refine fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ?_) fun _ z hz hm => ?_
  · cases e <;> cases hd <;> simp [Mark, Pay.name, Entry.dec]
  · cases e <;> cases hd <;> cases z <;> simp only [Mark, Pay.name] at hm <;>
      first | omega | exact once rfl _ hz (by simpa using hm)

theorem fresh_dealing (I : Once.Inv x) {a} (h : c.actDealing .none au x a = some r) : Fresh x r.facts := by
  cases a <;> simp only [Ctx.actDealing] at h <;> first
    | exact fresh_deal h | exact fresh_state I h | exact fresh_ask h | exact fresh_answer h | exact fresh_forward h
    | exact fresh_rebuild h | exact fresh_help h | exact fresh_relay h | skip
  · simp only [Ctx.actGood, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, pay, -, h⟩ := h
    split at h
    · obtain ⟨-, rfl⟩ := ite_some h; exact fresh_none (by simp [Ctx.goodFacts])
    · cases h
  · simp only [Ctx.actConfirm, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, -, q, -, lvs, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    exact fresh_none (by simp)
  · simp only [Ctx.actHelped, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    exact fresh_none (by simp)
end Gyre.Async.Digests.Witness
