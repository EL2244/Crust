import Mathlib
import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Model.OpeningGate
import Gyre.Async.Quantum.Proof.Hashed.KeepBase
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {D : Digs P A} {c : Ctx K A P} {way : Way A} {σ σ' : State P A} {a : Act P A} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A}
theorem step_loc {pid b} (h : step D c way (.loc pid b) σ = some σ') :
    ∃ x r, σ.running pid = some x ∧ act D c .none (c.auth σ) x way b = some r ∧ σ' = σ.add pid x r := by
  simp only [step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, r, hr, rfl⟩ := h
  exact ⟨x, r, hx, hr, rfl⟩
theorem step_old (h : ∀ pid b, a ≠ .loc pid b) : step D c way a σ = c.step .none a σ := by
  cases a <;> first | rfl | exact absurd rfl (h _ _)
theorem later (h : step D c way a σ = some σ') {n : ℕ} {x} (hx : σ.procs[n]? = some x) : ∃ x', σ'.procs[n]? = some x' ∧ Later x x' := by
  by_cases ha : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := ha
    obtain ⟨x0, r, h0, -, rfl⟩ := step_loc h
    exact add_later r h0 hx
  · rw [step_old fun pid b e => ha ⟨pid, b, e⟩] at h
    exact step_later h hx
theorem grows (h : step D c way a σ = some σ') {x} (hx : x ∈ σ.procs) :
    ∃ x' ∈ σ'.procs, x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨x', h1, h2⟩ := later h hn
  exact ⟨x', List.mem_of_getElem? h1, h2.party, h2.mem⟩
def New (D : Digs P A) (c : Ctx K A P) (way : Way A) (σ : State P A) (x : Proc P A) (fs : List (Fact P A)) : Act P A → Prop
  | .approve _ t => fs = [.ok t]
  | .loc _ b => ∃ r, act D c .none (c.auth σ) x way b = some r ∧ fs = r.facts
  | .arrive .. => ∃ m ∈ σ.net, fs = c.take .none (c.auth σ) x m.p m.x.2
  | .inject _ q m => c.cor q = true ∧ fs = c.take .none (c.auth σ) x q m
  | _ => False
def actor : Act P A → ℕ | .approve n _ | .loc n _ | .arrive n _ | .inject n .. => n | _ => 0
theorem origin (h : step D c way a σ = some σ') {n : ℕ} {x'} (hx' : σ'.procs[n]? = some x') {y} (hy : y ∈ x'.mem) :
    (∃ x, σ.procs[n]? = some x ∧ y ∈ x.mem) ∨ ∃ x fs, n = actor a ∧ σ.running n = some x ∧ New D c way σ x fs a ∧ y ∈ fs ∧ ∀ z ∈ fs, z ∈ x'.mem := by
  by_cases ha : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := ha
    obtain ⟨x0, r, h0, hr, rfl⟩ := step_loc h
    by_cases e : n = pid
    · subst e
      rw [add_self r h0] at hx'
      cases hx'
      exact (List.mem_append.1 hy).elim (fun k => .inr ⟨x0, _, rfl, h0, ⟨r, hr, rfl⟩, k, fun z hz => List.mem_append_left _ hz⟩)
        fun k => .inl ⟨x0, (running_some.1 h0).1, k⟩
    · exact .inl ⟨x', by simpa only [State.add, List.getElem?_set_ne (Ne.symm e)] using hx', hy⟩
  · rw [step_old fun pid b e => ha ⟨pid, b, e⟩] at h
    cases hn : σ.procs[n]? with
    | none => rw [(step_new h hn hx').2.2.1] at hy; cases hy
    | some x =>
      rcases step_row h hn hx' with rfl | ⟨_, _, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
      · exact .inl ⟨_, rfl, hy⟩
      · exact .inl ⟨x, rfl, hy⟩
      · refine (List.mem_append.1 hy).elim (fun k => .inr ⟨x, fs, ?_, running_some.2 ⟨hn, hup⟩, ?_, k, fun z hz => List.mem_append_left _ hz⟩)
          fun k => .inl ⟨x, rfl, k⟩
        · cases a <;> first | exact hA.1.symm | exact hA.elim
        · cases a
          case approve => exact hA.2.2
          case loc => exact absurd ⟨_, _, rfl⟩ ha
          case arrive => exact hA.2.elim fun m e => ⟨m, List.mem_of_getElem? e.1, e.2.2⟩
          case inject => exact ⟨by simpa using hA.2.1, hA.2.2⟩
          all_goals exact hA.elim
      · exact .inl ⟨x, rfl, hy⟩

def tame : Pay P A → Prop
  | .deal .. | .answer .. | .forward .. | .complaint .. | .help .. | .mulVec .. | .proof .. => False
  | _ => True
def Tame (c : Ctx K A P) (x : Proc P A) (fs : List (Fact P A)) : Fact P A → Prop
  | .made _ _ pay | .got _ _ pay => tame pay
  | .dealt .. => False
  | .proved s st run j pf => run = 1 ∧ pf.dg.isSome ∧ pf.hashes = [] ∧ (∃ sh, c.live x s = some (j, sh)) ∧ x.provedIn s st 1 = false ∧
      ∀ pf', .proved s st run j pf' ∈ fs → pf' = pf
  | _ => True
theorem tame_toAll {fs s j} {pay : ℕ → Pay P A} (h : ∀ l, tame (pay l)) : ∀ y ∈ toAll s j pay, Tame c x fs y := fun y hy => by
  obtain ⟨l, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := Basic.mem_toAll hy <;> exact h _
theorem calc_tame {a : Calc P A} (hb : ¬ Changed (.arith a)) (h : c.actCalc .none au x a = some r) : ∀ y ∈ r.facts, Tame c x r.facts y := by
  cases a
  case mulSend => exact absurd trivial hb
  case mulKing => exact absurd trivial hb
  case check s st =>
    simp only [Ctx.actCalc, Ctx.actCheck, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, none_apply,
      Bool.false_eq_true, if_false, Bool.false_or, Bool.not_eq_true'] at h
    obtain ⟨y, hy, pub, -, dg, -, hp, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨⟨rfl, rfl, rfl, ⟨y.2, hy⟩, hp, fun pf' e => ?_⟩, tame_toAll fun _ => trivial⟩
    rcases List.mem_cons.1 e with e | e
    · cases e; rfl
    · exact absurd e Opening.proved_not_toAll
  all_goals
    simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
      Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actTake, Ctx.actFallback, Ctx.actProofHold,
      Ctx.actProofEcho, Ctx.actEndsShow, Ctx.actEndsDec, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    repeat' (first
      | (subst h)
      | (obtain rfl := Option.some.inj h)
      | (split at h)
      | (obtain ⟨_, _, h⟩ := h)
      | (obtain ⟨_, h⟩ := h)
      | (cases h))
    all_goals
      simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
    all_goals
      repeat' (first | trivial | exact tame_toAll fun _ => trivial | constructor | intro _ | split)
theorem tame_kind {fs y} (h : factKind y ∉ [6, 17, 101, 103, 105, 106, 108, 111, 201, 203, 205, 206, 208, 211]) : Tame c x fs y := by
  cases y <;> try trivial
  case made s l pay => cases pay <;> first | trivial | simp [factKind, payKind] at h
  case got s l pay => cases pay <;> first | trivial | simp [factKind, payKind] at h
  all_goals simp [factKind] at h
theorem help_facts {s b i} (h : c.actHelp .none x s b i = some r) : ∃ q j, .failed s b i q ∈ x.mem ∧
    ∀ z ∈ r.facts, ∃ l k lf, z = toPosition s j l (.help i b k lf) := by
  simp only [Ctx.actHelp, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, none_apply,
    Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨y, -, H, -, q, -, g, -, ⟨⟨hf, -⟩, -⟩, rfl⟩ := h
  exact ⟨q, y.1, of_decide_eq_true hf, fun z hz => (List.mem_map.1 hz).elim fun l e => ⟨l, _, _, e.2.symm⟩⟩
theorem act_tame {b : Local P A} (hb : ¬ Changed b) (hh : ∀ s n i, b ≠ .deal (.help s n i)) (h : act D c .none au x way b = some r) : ∀ y ∈ r.facts, Tame c x r.facts y := by
  have old (h : c.act .none au x b = some r) (k : ∀ n ∈ actKinds b, n ∉ [6, 17, 101, 103, 105, 106, 108, 111, 201, 203, 205, 206, 208, 211]) :
    ∀ y ∈ r.facts, Tame c x r.facts y := fun y hy => tame_kind (k _ (act_kinds h y hy))
  rcases b with a | a | _ | a | _ | _ | _ | _
  · cases a <;> first | exact absurd trivial hb | exact absurd rfl (hh _ _ _) | exact old h (by simp [actKinds, dealKinds])
  · refine calc_tame (au := au) hb ?_
    cases a <;> first | exact absurd trivial hb | exact h
  · exact old h (by simp [actKinds])
  · cases a <;> exact old h (by simp [actKinds, outKinds])
  all_goals exact old h (by simp [actKinds])
end Gyre.Async.Hashed.Lifts
