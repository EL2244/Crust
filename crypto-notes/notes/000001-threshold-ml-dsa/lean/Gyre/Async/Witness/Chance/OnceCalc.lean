import Gyre.Async.Witness.Chance.OnceDef
set_option linter.unusedSectionVars false
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {c : Ctx K A P} {x : Proc P A} {r : Res P A} {s : Sid P A} {st : Step}

theorem fresh_toKings (h : c.actToKings .none x s st = some r) : Fresh x r.facts := by
  simp only [Ctx.actToKings, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at t
  refine fresh_of (fun k => .toKing st (kingVec s.f (c.stepVals .none s pub st (c.stepPt .none x s pub)) k)) (.head _)
    (fun s' l y hy => ?_) (fun _ => ⟨.inl rfl, rfl, rfl, rfl⟩) fun _ => old_used t.2 rfl (.inl rfl)
  rcases List.mem_cons.1 hy with e | hy
  · cases e
  split at hy
  · simp at hy
  · exact made_toAll hy
theorem fresh_showPts (h : c.actShowPts .none x s st = some r) : Fresh x r.facts := by
  simp only [Ctx.actShowPts, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at t
  refine fresh_of (fun _ => .shown st (c.stepVals .none s pub st (c.stepPt .none x s pub))) (.head _)
    (fun s' l y hy => ?_) (fun _ => ⟨.inr (.inl rfl), rfl, rfl, rfl⟩) fun _ => old_used t.2 rfl (.inr (.inl rfl))
  rcases List.mem_cons.1 hy with e | hy
  · cases e
  split at hy
  · simp at hy
  · exact made_toAll hy
theorem fresh_part (h : c.actPart .none x s st = some r) : Fresh x r.facts := by
  simp only [Ctx.actPart, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
  refine fresh_of (fun k => Pay.part st (c.partVals .none s st (Ctx.dealersOn .none s pub) k y.1
      (c.stepVals .none s pub st (c.myPt x s)) fun i l => (Ctx.keyHere .none x s pub y.1 (i, l)).getD 0))
    (z₀ := .used s st 1 pub) (by simp) (fun s' l y hy => ?_) (fun _ => ⟨.inr (.inr rfl), rfl, rfl, rfl⟩)
    fun _ => old_used t.1.2 rfl (.inr (.inr rfl))
  simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, false_or] at hy
  rcases hy with (hy | ⟨k, -, hy⟩) | hy
  · split at hy <;> simp at hy
  · split at hy <;> cases hy
    exact ⟨rfl, rfl⟩
  · split at hy <;> simp at hy
theorem fresh_king {js m} (h : c.actKing .none x s st js m = some r) : Fresh x r.facts := by
  simp only [Ctx.actKing, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at t
  exact fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ⟨.inl ⟨rfl, rfl⟩, rfl, rfl⟩) fun _ => old_king t.1.2 rfl (.inl ⟨rfl, rfl⟩)
theorem fresh_kingSum (h : c.actKingSum .none x s st = some r) : Fresh x r.facts := by
  simp only [Ctx.actKingSum, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at t
  exact fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ⟨.inr ⟨rfl, rfl⟩, rfl, rfl⟩) fun _ => old_king t.1.2 rfl (.inr ⟨rfl, rfl⟩)
theorem fresh_mulKing {js m} (h : c.actMulKing .none x s st js m = some r) : Fresh x r.facts := by
  simp only [Ctx.actMulKing, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, zs, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at t
  refine fresh_of _ (z₀ := .king s st 2) (by simp) (fun s' l y hy => made_toAll ((List.mem_append.1 hy).resolve_left ?_))
    (fun _ => ⟨.inl ⟨rfl, rfl⟩, rfl, rfl⟩) fun _ => old_king t.1.1 rfl (.inl ⟨rfl, rfl⟩)
  simp
theorem fresh_digestEcho (h : c.actDigestEcho .none x s st = some r) : Fresh x r.facts := by
  simp only [Ctx.actDigestEcho, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at t
  refine fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ⟨rfl, rfl, rfl⟩) fun _ z hz hm => ?_
  have := List.findSome?_eq_none_iff.1 t.1 z hz
  cases z <;> simp only [Mark, Pay.name] at hm <;> first | omega | simp_all
theorem fresh_check (h : c.actCheck .none x s st = some r) : Fresh x r.facts := by
  simp only [Ctx.actCheck, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, dg, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.not_eq_true'] at t
  exact fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ⟨.inl ⟨rfl, rfl⟩, rfl, rfl⟩) fun _ => old_proved t rfl (.inl ⟨rfl, rfl⟩)
theorem fresh_proofEcho {run j} (h : c.actProofEcho .none x s st run j = some r) : Fresh x r.facts := by
  simp only [Ctx.actProofEcho, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, pf, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at t
  refine fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ z hz hm => ?_
  have := List.any_eq_false.1 t.2 z hz
  cases z <;> simp only [Mark, Pay.name] at hm <;> first | omega | simp_all
theorem fresh_endsShow {run j} (h : c.actEndsShow .none x s st run j = some r) : Fresh x r.facts := by
  simp only [Ctx.actEndsShow, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, pf, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.not_eq_true'] at t
  refine fresh_of _ (.head _) (fun s' l y hy => made_toAll ((List.mem_cons.1 hy).resolve_left nofun))
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ z hz hm => ?_
  have := List.any_eq_false.1 t z hz
  cases z <;> simp only [Mark, Pay.name] at hm <;> first | omega | simp_all
theorem fresh_two {j pub pf} {v : ℕ → List A} {n : ℕ → ℕ} {u u' : Prop} [Decidable u] [Decidable u']
    (t : x.provedIn s st 2 = false) : Fresh x (.used s st 2 pub :: .proved s st 2 j pf ::
      if u then (if u' then [.opened s st []] else []) else
        toAll s j (fun k => .mulVec st (v k) (n k)) ++ toAll s j fun _ => .proof st pf) := by
  have two {s' l w} (h : Fact.made s' l w ∈ .used s st 2 pub :: .proved s st 2 j pf ::
      if u then (if u' then [.opened s st []] else []) else
        toAll s j (fun k => .mulVec st (v k) (n k)) ++ toAll s j fun _ => .proof st pf) :
      s' = s ∧ (w = .mulVec st (v l) (n l) ∨ w = .proof st pf) := by
    simp only [List.mem_cons, reduceCtorEq, false_or] at h
    split at h
    · split at h <;> simp at h
    · exact (List.mem_append.1 h).elim (fun h => (made_toAll h).imp_right .inl) fun h => (made_toAll h).imp_right .inr
  intro s' l w hw
  obtain ⟨rfl, e⟩ := two hw
  refine ⟨⟨_, .tail _ (.head _), ?_⟩, ?_, fun w' hw' n => ?_⟩
  · rcases e with rfl | rfl
    exacts [⟨.inr ⟨.inl rfl, rfl⟩, rfl, rfl⟩, ⟨.inr ⟨.inr rfl, rfl⟩, rfl, rfl⟩]
  · rcases e with rfl | rfl
    exacts [old_proved t rfl (.inr ⟨.inl rfl, rfl⟩), old_proved t rfl (.inr ⟨.inr rfl, rfl⟩)]
  · obtain ⟨-, e'⟩ := two hw'
    rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;> first | rfl | simp [Pay.name] at n
theorem fresh_mulSend {salts} (h : c.actMulSend .none x s st salts = some r) : Fresh x r.facts := by
  simp only [Ctx.actMulSend, Option.bind_eq_some_iff] at h
  obtain ⟨y, -, pub, -, h⟩ := h
  obtain ⟨t, rfl⟩ := ite_some h
  simp only [none_apply, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at t
  exact fresh_two t.2

theorem fresh_calc {au a} (h : c.actCalc .none au x a = some r) : Fresh x r.facts := by
  cases a <;> simp only [Ctx.actCalc] at h
  case toKings => exact fresh_toKings h
  case king => exact fresh_king h
  case showPts => exact fresh_showPts h
  case part => exact fresh_part h
  case kingSum => exact fresh_kingSum h
  case digestEcho => exact fresh_digestEcho h
  case check => exact fresh_check h
  case mulSend => exact fresh_mulSend h
  case proofEcho => exact fresh_proofEcho h
  case endsShow => exact fresh_endsShow h
  case mulKing => exact fresh_mulKing h
  all_goals
    simp only [Ctx.actOpened, Ctx.actShowDec, Ctx.actDigestHold, Ctx.actTake, Ctx.actFallback, Ctx.actProofHold,
      Ctx.actEndsDec, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    repeat (obtain ⟨_, h⟩ := h)
    exact fresh_none (by simp)
end Gyre.Async.Digests.Witness
