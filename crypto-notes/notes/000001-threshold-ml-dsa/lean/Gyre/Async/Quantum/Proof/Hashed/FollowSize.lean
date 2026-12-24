import Gyre.Async.Quantum.Proof.Hashed.FollowMem
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Follow
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Rename
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A} {σ : State P A}

def size (σ : State P A) : ℕ := (σ.procs.map (·.mem.length)).sum
theorem size_map {σ' : State P A} (g : Proc P A → Proc P A) (h : σ'.procs = σ.procs.map g)
    (e : ∀ x, (g x).mem.length = x.mem.length) : size σ' = size σ := by
  simp only [size, h, List.map_map, Function.comp_def, e]
theorem size_open (O : Opn P A) : size (O.state σ) = size σ := size_map O.proc rfl fun _ => List.length_map _
theorem size_sh (T : Sh K A P) : size (T.state σ) = size σ := size_map T.proc rfl fun _ => List.length_map _
theorem size_mv (m : Mv K A P) : size (m.state σ) = size σ := size_map m.proc rfl fun _ => List.length_map _
theorem size_add {pid} (h : σ.running pid = some x) (hr : r.facts ≠ []) : size σ < size (σ.add pid x r) := by
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 (Basic.running_some.1 h).1
  have := List.length_pos_iff.2 hr
  have hn' : pid < (σ.procs.map (·.mem.length)).length := by simpa using hn
  have k := List.sum_take_add_sum_drop (σ.procs.map (·.mem.length)) pid
  rw [List.drop_eq_getElem_cons hn', List.sum_cons, List.getElem_map, e] at k
  simp only [size, State.add, List.map_set, List.sum_set, if_pos hn', List.length_append]
  omega
def Member (x : Proc P A) : Prop := ∀ s j sh, .joined s j sh ∈ x.mem → j ∈ s.members
theorem help_ne (hm : Member x) {s b i} (h : c.actHelp .none x s b i = some r) : r.facts ≠ [] := by
  simp only [Ctx.actHelp, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨y, hy, H, -, q, -, g, -, ⟨⟨-, hi⟩, -⟩, rfl⟩ := h
  exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hm _ _ _ (Basic.live_some hy).2, decide_eq_true hi⟩))
theorem deal_ne (hm : Member x) {a} (h : c.actDealing .none au x a = some r) : r.facts ≠ [] := by
  cases a
  case help => exact help_ne hm h
  all_goals simp only [Ctx.actDealing, Ctx.actDeal, Ctx.actGood, Ctx.actState, Ctx.actAsk, Ctx.actAnswer, Ctx.actForward,
    Ctx.actRebuild, Ctx.actConfirm, Ctx.actRelay, Ctx.actHelped, Ctx.goodFacts, Opening.flag_off, Bool.false_eq_true, if_false, Bool.false_or,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
    repeat' first
    | (subst h; exact List.cons_ne_nil _ _)
    | (have e := (Basic.ite_some h).2; subst e; exact List.cons_ne_nil _ _)
    | simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
        Option.some.injEq, reduceCtorEq] at h
    | split at h
    | (subst h; simp_all; done)
    | obtain ⟨_, h⟩ := h
theorem calc_ne {a} (h : c.actCalc .none au x a = some r) : r.facts ≠ [] := by
  cases a <;> simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts,
    Ctx.actShowDec, Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake,
    Ctx.actFallback, Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Opening.flag_off, Bool.false_eq_true, if_false, Bool.false_or,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
    repeat' first
    | (subst h; exact List.cons_ne_nil _ _)
    | (have e := (Basic.ite_some h).2; subst e; exact List.cons_ne_nil _ _)
    | simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
        Option.some.injEq, reduceCtorEq] at h
    | split at h
    | (subst h; simp_all; done)
    | obtain ⟨_, h⟩ := h
theorem act_ne (hm : Member x) {F b} (hF : F = .none ∨ F = .only .joinAnyShare ∧ ∃ s, b = .join s) (h : c.act F au x b = some r) :
    r.facts ≠ [] := by
  rcases hF with rfl | ⟨rfl, s, rfl⟩
  · rcases b with a | a | a | a | _ | _ | _ | _
    · exact deal_ne hm h
    · exact calc_ne (au := au) h
    all_goals (try cases a) <;> simp only [Ctx.act, Ctx.actAttempt, Ctx.actOut, Ctx.actGive, Ctx.actAck, Ctx.actEndorse, Ctx.actResult,
      Ctx.actHoldOut, Ctx.actDecode, Ctx.signObj, Ctx.actJoin, Ctx.actEcho, Ctx.actHold, Ctx.actSend, Opening.flag_off,
      Bool.false_eq_true, if_false, Bool.false_or,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
    repeat' first
    | (subst h; exact List.cons_ne_nil _ _)
    | (have e := (Basic.ite_some h).2; subst e; exact List.cons_ne_nil _ _)
    | simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
        Option.some.injEq, reduceCtorEq] at h
    | split at h
    | (subst h; simp_all; done)
    | obtain ⟨_, h⟩ := h
  · simp only [Ctx.act, Ctx.actJoin] at h
    repeat' first
    | (subst h; exact List.cons_ne_nil _ _)
    | (have e := (Basic.ite_some h).2; subst e; exact List.cons_ne_nil _ _)
    | simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
        Option.some.injEq, reduceCtorEq] at h
    | split at h
    | (subst h; simp_all; done)
    | obtain ⟨_, h⟩ := h
end Gyre.Async.Hashed.Follow
