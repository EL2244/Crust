import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Signing.ActsDeal
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {x : Proc P A} {au : P → Signed P A → Bool} {r : Res P A}
variable {σ σ' : State P A}

theorem step_had {a : Act P A} (h : c.step .none a σ = some σ') {y : Fact P A} (hy : σ'.Had y) :
    σ.Had y ∨ (∃ pid b x r, a = .loc pid b ∧ σ.running pid = some x ∧ c.act .none (c.auth σ) x b = some r ∧
      y ∈ r.facts) ∨ (Basic.factKind y ≠ 2 ∧ Basic.factKind y ≠ 16) := by
  obtain ⟨x', hx', hm⟩ := hy
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx'
  cases h0 : σ.procs[n]? with
  | none => rw [(Basic.step_new h h0 hn).2.2.1] at hm; cases hm
  | some x =>
    have old : y ∈ x.mem → σ.Had y := fun k => ⟨x, List.mem_of_getElem? h0, k⟩
    rcases Basic.step_row h h0 hn with rfl | ⟨-, -, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, e, -, -, -, rfl⟩
    · exact .inl (old hm)
    · exact .inl (old hm)
    · rcases List.mem_append.1 hm with hm | hm
      · cases a with
        | approve p t =>
          obtain ⟨-, -, rfl⟩ := hA
          obtain rfl := List.mem_singleton.1 hm
          exact .inr (.inr (by simp [Basic.factKind]))
        | loc p b =>
          obtain ⟨rfl, r, hr, rfl⟩ := hA
          exact .inr (.inl ⟨p, b, x, r, rfl, Basic.running_some.2 ⟨h0, hup⟩, hr, hm⟩)
        | arrive p idx =>
          obtain ⟨-, m, -, -, rfl⟩ := hA
          have := Basic.take_kinds y hm
          exact .inr (.inr (by omega))
        | inject p q m =>
          obtain ⟨-, -, rfl⟩ := hA
          have := Basic.take_kinds y hm
          exact .inr (.inr (by omega))
        | _ => exact hA.elim
      · exact .inl (old hm)
    · exact .inl (old hm)

theorem act_joined {b : Local P A} (h : c.act .none au x b = some r) {s j sh} (hy : .joined s j sh ∈ r.facts) :
    b = .join s := by
  have hk := Basic.act_kinds h _ hy
  cases b with
  | join s' =>
    obtain ⟨_, _, -, -, -, -, -, -, rfl⟩ := Basic.actJoin_some h
    cases List.mem_singleton.1 hy
    rfl
  | deal a => cases a <;> simp [Basic.factKind, Basic.actKinds, Basic.dealKinds] at hk
  | out a => cases a <;> simp [Basic.factKind, Basic.actKinds, Basic.outKinds] at hk
  | _ => simp [Basic.factKind, Basic.actKinds, Basic.calcKinds] at hk

theorem not_used_toAll {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} {s' st run pub} :
    Fact.used s' st run pub ∉ toAll s j pay := fun h => by
  obtain ⟨l, -, e⟩ := List.mem_map.1 h
  split at e <;> cases e

theorem show_facts {s st} (h : c.actShowPts .none x s st = some r) : ∃ y pub tl, c.live x s = some y ∧
    c.gate .none x s st 1 = some pub ∧ r.facts = .used s st 1 pub :: tl ∧ ∀ s' st' run pub', .used s' st' run pub' ∉ tl := by
  simp only [Ctx.actShowPts, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨y, hy, pub, hg, -, rfl⟩ := h
  refine ⟨y, pub, _, hy, hg, rfl, fun s' st' run pub' e => ?_⟩
  split at e
  · simp at e
  · exact not_used_toAll e

theorem step_joined {a : Act P A} (h : c.step .none a σ = some σ') {s} (hs : σ'.Joined s) :
    σ.Joined s ∨ ∃ pid, a = .loc pid (.join s) := by
  obtain ⟨j, sh, hy⟩ := hs
  rcases step_had h hy with k | ⟨pid, b, x, r, rfl, -, hr, k⟩ | k
  · exact .inl ⟨j, sh, k⟩
  · exact .inr ⟨pid, by rw [act_joined hr k]⟩
  · exact (k.1 rfl).elim

end Gyre.Async.Both
