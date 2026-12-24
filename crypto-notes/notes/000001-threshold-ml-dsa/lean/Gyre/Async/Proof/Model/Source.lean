import Gyre.Async.Proof.Model.Top
import Gyre.Async.Statement.Model.Source

namespace Gyre.Async

open Gyre.Async.Basic Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {F : Faults} {σ σ' : State P A}

theorem Ctx.signs_of_outcome {x : Proc P A} {s r j sg} (h : c.outcome F x s r = some (j, some sg)) :
    ∃ pub xs, c.Signs F x.mem s r pub xs sg ∧ pub.msgs.length = j := by
  simp only [Ctx.outcome, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨pub, hp, xs, ho, m, hm, rfl, e⟩ := h
  exact ⟨pub, xs, ⟨startedOn_mem hp, Opening.openedAt_mem ho, m, hm, e⟩, rfl⟩

namespace Source

def Kept (c : Ctx K A P) (F : Faults) (M : List (Fact P A)) (s : Sid P A) (j : ℕ) (sg : A) : Prop :=
  ∃ r pub xs, c.Signs F M s r pub xs sg ∧ pub.msgs.length = j

theorem Kept.grow {M : List (Fact P A)} (fs : List (Fact P A)) {s j sg} (h : Kept c F M s j sg) : Kept c F (fs ++ M) s j sg :=
  let ⟨r, pub, xs, ⟨u, o, e⟩, l⟩ := h
  ⟨r, pub, xs, ⟨List.mem_append_right _ u, List.mem_append_right _ o, e⟩, l⟩

theorem act_kept {au : P → Signed P A → Bool} {x : Proc P A} {b : Local P A} {r : Res P A} (h : c.act F au x b = some r) {s j sg}
    (hz : .result s j sg ∈ r.facts) : Kept c F x.mem s j sg := by
  have hk := act_kinds h _ hz
  cases b with
  | attempts a =>
    obtain ⟨s', b, y, j', sg', -, -, ho, rfl⟩ := Calc.attempt_adds (au := au) (a := a) h
    cases List.mem_singleton.1 hz
    exact ⟨b, Ctx.signs_of_outcome ho⟩
  | deal a => cases a <;> simp [factKind, actKinds, dealKinds] at hk
  | out a => cases a <;> simp [factKind, actKinds, outKinds] at hk
  | _ => simp [factKind, actKinds, calcKinds] at hk

def Inv (c : Ctx K A P) (F : Faults) (σ : State P A) : Prop :=
  ∀ (a : ℕ) x, σ.procs[a]? = some x → ∀ s j sg, .result s j sg ∈ x.mem → Kept c F x.mem s j sg

theorem inv_step {act : Act P A} (I : Inv c F σ) (h : c.step F act σ = some σ') : Inv c F σ' := by
  intro a x' hx' s j sg hz
  cases hx : σ.procs[a]? with
  | none =>
    rw [(step_new h hx hx').2.2.1] at hz
    cases hz
  | some x =>
    rcases step_row h hx hx' with rfl | ⟨-, -, rfl⟩ | ⟨-, fs, rfl, hA⟩ | ⟨w, e, -, -, -, rfl⟩
    · exact I a _ hx s j sg hz
    · exact I a x hx s j sg hz
    · refine Kept.grow fs ?_
      rcases List.mem_append.1 hz with hz | hz
      · have take : ∀ {q m}, fs = c.take F (c.auth σ) x q m → Kept c F x.mem s j sg := fun e => by
          have := take_kinds _ (e ▸ hz)
          simp [factKind] at this
        cases act with
        | approve b t =>
          rw [hA.2.2, List.mem_singleton] at hz
          cases hz
        | loc b l =>
          obtain ⟨-, r, hr, rfl⟩ := hA
          exact act_kept hr hz
        | arrive b idx =>
          obtain ⟨-, m, -, -, e⟩ := hA
          exact take e
        | inject b q m => exact take hA.2.2
        | _ => exact hA.elim
      · exact I a x hx s j sg hz
    · exact I a x hx s j sg hz

theorem inv_reach (h : c.Reachable F σ) : Inv c F σ := by
  induction h with
  | refl => simp [Inv, State.init]
  | tail _ hs ih => exact hs.elim fun _ k => inv_step ih k

end Source

theorem Top.oneSource (c : Ctx K A P) : c.AlwaysNoLuck (c.OneSource Faults.none) := by
  intro hG σ hR hN
  refine ⟨fun x hx => (List.mem_iff_getElem?.1 hx).elim fun a ha => Source.inv_reach hR a x ha, ?_⟩
  rintro x hx x' hx' s r r' pub pub' xs xs' sg sg' ⟨u, o, m, hm, e⟩ ⟨u', o', m', hm', e'⟩ hl
  have I := Opening.inv_reach (Top.openingRows c) hG σ hR hN
  have hD := Top.oneDecision c hG σ hR
  have v := used_attempt I rfl ⟨x, hx, u⟩
  have v' := used_attempt I rfl ⟨x', hx', u'⟩
  obtain ⟨q, p, rfl⟩ := I.facts x hx _ o
  obtain ⟨q', p', rfl⟩ := I.facts x' hx' _ o'
  obtain rfl := presc_unique hG hD p v
  obtain rfl := presc_unique hG hD p' v'
  rcases lt_trichotomy r r' with hlt | rfl | hlt
  · rw [earlier_unsigned hG hD v v' hlt hl hm] at e
    cases e
  · obtain rfl := presc_unique hG hD v v'
    exact ⟨rfl, rfl, rfl⟩
  · rw [earlier_unsigned hG hD v' v hlt hl.symm hm'] at e'
    cases e'

end Gyre.Async
