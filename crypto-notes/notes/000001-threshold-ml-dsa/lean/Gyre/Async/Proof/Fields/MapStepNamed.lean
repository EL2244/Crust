import Gyre.Async.Proof.Signing.MapStepFactsKeygen
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Gyre.Async.Checks
open Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
  {s : Sid P A} {st : Step} {run j : ℕ} {pf : Proof P A} {x : Proc P A} {au : P → Signed P A → Bool} {σ : State P A}

theorem calc_digest {a : Calc P A} {r : Res P A} (h : c.actCalc .none au x a = some r)
    (hp : .proved s st 1 j pf ∈ r.facts) : ∀ d ∈ pf.dg, d.sid = s := by
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Basic.none_apply,
    Bool.false_or, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
  case check s' st' =>
    obtain ⟨y, hy, pub, -, dg, hd, -, rfl⟩ := h
    obtain ⟨⟩ := (List.mem_cons.1 hp).resolve_right proved_not_toAll
    rintro d ⟨⟩
    exact (Calc.heldDigest_mem hd).2.1
  all_goals
    exfalso
    repeat' (first | subst h | obtain ⟨_, h⟩ := h)
    simp only [List.mem_cons, List.mem_append, List.cons_append, List.mem_map, List.mem_ite_nil_left,
      List.mem_ite_nil_right, List.not_mem_nil, proved_not_toAll, reduceCtorEq, false_or, or_false, and_false,
      exists_false, Fact.proved.injEq, OfNat.one_ne_ofNat, false_and] at hp
  all_goals
    first
      | (split_ifs at hp <;> simp [proved_not_toAll] at hp)
      | (obtain ⟨k, -, hp⟩ := hp; split_ifs at hp)
theorem held_not_toAll {s' : Sid P A} {j' : ℕ} {pay : ℕ → Pay P A} : .proofHeld s st run j pf ∉ toAll s' j' pay := fun h => by
  obtain ⟨l, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := Basic.mem_toAll h <;> cases e
theorem calc_echoed {a : Calc P A} {r : Res P A} (h : c.actCalc .none au x a = some r)
    (hp : .proofHeld s st run j pf ∈ r.facts) : .proofEchoed s st run j pf ∈ x.mem := by
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Basic.none_apply,
    Bool.false_or, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
  case proofHold s' st' run' j' =>
    obtain ⟨y, hy, pf', -, ⟨⟨h1, -⟩, -⟩, rfl⟩ := h
    obtain ⟨⟩ := List.mem_singleton.1 hp
    simpa [Proc.has] using h1
  all_goals
    exfalso
    repeat' (first | subst h | obtain ⟨_, h⟩ := h)
    simp only [List.mem_cons, List.mem_append, List.cons_append, List.mem_map, List.mem_ite_nil_left,
      List.mem_ite_nil_right, List.not_mem_nil, held_not_toAll, reduceCtorEq, false_or, or_false, and_false,
      exists_false, false_and] at hp
  all_goals
    first
      | (split_ifs at hp <;> simp [held_not_toAll] at hp)
      | (obtain ⟨k, -, hp⟩ := hp; split_ifs at hp)
theorem calc_origin {σ' : State P A} {act} (hs : c.step .none act σ = some σ') {y : Fact P A}
    (hk : y = .proved s st run j pf ∨ y = .proofHeld s st run j pf) (hy : σ'.Had y) :
    σ.Had y ∨ ∃ x ∈ σ.procs, ∃ a r, c.actCalc .none (c.auth σ) x a = some r ∧ y ∈ r.facts := by
  obtain ⟨x', hx', hy⟩ := hy
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  rcases Basic.mem_origin hs ha hy with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
  · exact .inl ⟨x, List.mem_of_getElem? hx, k⟩
  have hm : x ∈ σ.procs := List.mem_of_getElem? (Basic.running_some.1 hx).1
  have take : ∀ {q m}, y ∉ c.take .none (c.auth σ) x q m := fun {q m} k => by
    cases m with
    | frame fr => rcases Basic.takeFrame_kinds _ k with ⟨H, e⟩ | e <;> rcases hk with rfl | rfl <;> cases e
    | give s j v => rcases hk with rfl | rfl <;> cases (Output.takeGive_mem k).1
    | obj q' b => rcases hk with rfl | rfl <;> simp [Ctx.take] at k
  cases act with
  | approve b t =>
    obtain ⟨-, -, rfl⟩ := hA
    rcases hk with rfl | rfl <;> simp at k
  | loc b l =>
    obtain ⟨-, r, hr, rfl⟩ := hA
    have hk' := Basic.act_kinds hr _ k
    rcases l with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ <;>
      try (exfalso; rcases hk with rfl | rfl <;> simp [Basic.actKinds, Basic.dealKinds, Basic.outKinds, Basic.factKind] at hk'; done)
    exact .inr ⟨x, hm, _, r, hr, k⟩
  | arrive b idx =>
    obtain ⟨-, g, -, -, rfl⟩ := hA
    exact absurd k take
  | inject b q g =>
    obtain ⟨-, -, rfl⟩ := hA
    exact absurd k take
  | _ => exact hA.elim
theorem proof_digest : ∀ σ, c.From .none σ → σ.Had (.proved s st 1 j pf) ∨ σ.Had (.proofHeld s st 1 j pf) →
    ∀ d ∈ pf.dg, d.sid = s := by
  have one : ∀ σ, c.From .none σ → σ.Had (.proved s st 1 j pf) → ∀ d ∈ pf.dg, d.sid = s := by
    refine Basic.reach_inductF c .none (fun _ hs ⟨x, hx, _⟩ => by simp [hs.1] at hx) fun σ σ' act _ ih hs h => ?_
    rcases calc_origin hs (.inl rfl) h with h | ⟨x, -, a, r, hr, k⟩
    exacts [ih h, calc_digest hr k]
  have two : ∀ σ, c.From .none σ → σ.Had (.proofHeld s st 1 j pf) → σ.Had (.proofEchoed s st 1 j pf) := by
    refine Basic.reach_inductF c .none (fun _ hs ⟨x, hx, _⟩ => by simp [hs.1] at hx) fun σ σ' act _ ih hs h => ?_
    rcases calc_origin hs (.inr rfl) h with h | ⟨x, hx, a, r, hr, k⟩
    exacts [Basic.had_step hs (ih h), Basic.had_step hs ⟨x, hx, calc_echoed hr k⟩]
  rintro σ hσ (h | h)
  · exact one σ hσ h
  · obtain ⟨x, hx, k⟩ := two σ hσ h
    obtain ⟨-, -, dg, d1, -, d3, -⟩ := ((mem_inv c σ hσ x hx).ok _ k).1 rfl
    intro d hd
    rw [d1] at hd
    exact Option.some.inj hd ▸ d3
end Gyre.Async.Checks
