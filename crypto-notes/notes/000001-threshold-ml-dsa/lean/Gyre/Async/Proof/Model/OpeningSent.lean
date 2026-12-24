import Gyre.Async.Proof.Model.BasicGroup

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Sent

open Gyre.Async.Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A}

def firstRun : Pay P A → Option Step
  | .toKing st _ | .shown st _ => some st
  | .fromKing st run _ => if run = 1 then some st else none
  | _ => none

def Started (M : List (Fact P A)) : Fact P A → Prop
  | .made s _ pay => ∀ st, firstRun pay = some st → ∃ pub, .used s st 1 pub ∈ M
  | _ => True

theorem Started.mono {M M' : List (Fact P A)} (h : ∀ y ∈ M, y ∈ M') {z : Fact P A} (hz : Started M z) :
    Started M' z := by
  cases z <;> first | trivial | exact fun st e => (hz st e).imp fun _ k => h _ k

theorem started_toAll {M : List (Fact P A)} {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A}
    (h : ∀ l st, firstRun (pay l) = some st → ∃ pub, .used s st 1 pub ∈ M) : ∀ z ∈ toAll s j pay, Started M z :=
  forall_mem_toAll.2 fun l _ => ⟨fun _ => trivial, fun _ => h l⟩

theorem started_other {M : List (Fact P A)} {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A}
    (h : ∀ l, firstRun (pay l) = none) : ∀ z ∈ toAll s j pay, Started M z :=
  started_toAll fun l st e => by rw [h l] at e; cases e

theorem calc_started {a : Calc P A} (h : c.actCalc Faults.none au x a = some r) :
    ∀ z ∈ r.facts, Started (r.facts ++ x.mem) z := by
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  case toKings s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2 trivial, fun _ =>
      started_toAll fun l st' e => ?_⟩⟩
    cases e
    exact ⟨pub, List.mem_append_left _ (List.mem_cons_self ..)⟩
  case showPts s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2 trivial, fun _ =>
      started_toAll fun l st' e => ?_⟩⟩
    cases e
    exact ⟨pub, List.mem_append_left _ (List.mem_cons_self ..)⟩
  case king s st js m =>
    obtain ⟨y, -, hc, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, started_toAll fun l st' e => ?_⟩
    cases e
    simp only [Faults.none, Bool.false_or, Bool.and_eq_true, Proc.usedStep, List.any_eq_true] at hc
    obtain ⟨z, hz, e⟩ := hc.1.1
    cases z <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, List.mem_append_right _ hz⟩
  case part s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, ?_⟩, ?_⟩, ?_⟩
    · exact forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2 trivial, fun _ _ k => nomatch k⟩
    · refine List.forall_mem_map.2 fun k _ => ?_
      by_cases e : k = y.1
      · rw [if_pos e]
        trivial
      · rw [if_neg e]
        exact fun _ e => nomatch e
    · exact forall_mem_ite.2 ⟨fun _ _ k => (nomatch k), fun _ => List.forall_mem_singleton.2 trivial⟩
  case kingSum s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, started_other fun _ => rfl⟩
  case digestEcho s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, started_other fun _ => rfl⟩
  case check s st =>
    obtain ⟨y, -, pub, -, dg, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, started_other fun _ => rfl⟩
  case take s st js =>
    obtain ⟨y, -, pub, -, dg, -, zs, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_map.2 fun _ _ => trivial⟩⟩
  case mulSend s st salts =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, forall_mem_ite.2 ⟨fun _ => ?_, fun _ =>
      List.forall_mem_append.2 ⟨started_other fun _ => rfl, started_other fun _ => rfl⟩⟩⟩⟩
    exact forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2 trivial, fun _ _ k => nomatch k⟩
  case proofEcho s st run j =>
    obtain ⟨y, -, pub, -, pf, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, started_other fun _ => rfl⟩
  case endsShow s st run j =>
    obtain ⟨y, -, pub, -, pf, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, started_other fun _ => rfl⟩
  case mulKing s st js m =>
    obtain ⟨y, -, pub, -, zs, -, -, rfl⟩ := h
    exact List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, List.forall_mem_map.2 fun _ _ => trivial⟩,
      started_other fun _ => rfl⟩
  case digestHold s st =>
    obtain ⟨y, -, dg, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial
  case proofHold s st run j =>
    obtain ⟨y, -, pf, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial
  all_goals
    obtain ⟨y, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial

theorem started_of_kind {M : List (Fact P A)} {z : Fact P A} (h : factKind z ≠ 108) : Started M z := by
  cases z
  case made s l pay => cases pay <;> first | exact absurd rfl h | exact fun _ e => nomatch e
  all_goals trivial

theorem act_started {b : Local P A} (h : c.act Faults.none au x b = some r) :
    ∀ z ∈ r.facts, Started (r.facts ++ x.mem) z := by
  intro z hz
  have hk := act_kinds h z hz
  cases b with
  | arith a => exact calc_started (au := au) h z hz
  | deal a => exact started_of_kind fun e => by cases a <;> simp [e, actKinds, dealKinds] at hk
  | out a => exact started_of_kind fun e => by cases a <;> simp [e, actKinds, outKinds] at hk
  | _ => exact started_of_kind fun e => by simp [e, actKinds] at hk

theorem post_made {b : Local P A} (h : c.act Faults.none au x b = some r) {q : P} {fr : Frame P A}
    (hp : (q, Msg.frame fr) ∈ r.posts) : fr.pay = .hello ∨ .made fr.sid fr.dst fr.pay ∈ x.mem := by
  refine (act_post_frame h hp).2.2.2.2.imp id fun hs => ?_
  have hk := act_kinds h _ hs
  cases b with
  | send s l pay =>
    obtain ⟨y, -, hm, -, -, rfl⟩ := actSend_some h
    cases List.mem_singleton.1 hs
    exact hm
  | deal a => cases a <;> simp [factKind, actKinds, dealKinds] at hk
  | out a => cases a <;> simp [factKind, actKinds, outKinds] at hk
  | _ => simp [factKind, actKinds, calcKinds] at hk

structure Inv (σ : State P A) : Prop where
  made : ∀ (a : ℕ) x, σ.procs[a]? = some x → ∀ z ∈ x.mem, Started x.mem z
  net : ∀ y ∈ σ.net, ∀ fr st, y.x.2 = .frame fr → firstRun fr.pay = some st →
    ∃ x pub, σ.procs[y.pid]? = some x ∧ x.party = y.p ∧ .used fr.sid st 1 pub ∈ x.mem

theorem inv_step {σ σ' : State P A} {act : Act P A} (I : Inv σ) (h : c.step Faults.none act σ = some σ') : Inv σ' := by
  have old : ∀ y ∈ σ.net, ∀ fr st, y.x.2 = .frame fr → firstRun fr.pay = some st →
      ∃ x pub, σ'.procs[y.pid]? = some x ∧ x.party = y.p ∧ .used fr.sid st 1 pub ∈ x.mem := fun y hy fr st e1 e2 => by
    obtain ⟨x, pub, hx, hp, k⟩ := I.net y hy fr st e1 e2
    obtain ⟨x', hx', hl⟩ := step_later h hx
    exact ⟨x', pub, hx', hl.party.trans hp, hl.mem _ k⟩
  refine ⟨fun a x' hx' z hz => ?_, fun y hy => ?_⟩
  · cases hx : σ.procs[a]? with
    | none =>
      rw [(step_new h hx hx').2.2.1] at hz
      cases hz
    | some x =>
      rcases step_row h hx hx' with rfl | ⟨-, -, rfl⟩ | ⟨-, fs, rfl, hA⟩ | ⟨w, e, -, -, -, rfl⟩
      · exact I.made a _ hx z hz
      · exact I.made a x hx z hz
      · rcases List.mem_append.1 hz with hz | hz
        · have take : ∀ {q m}, fs = c.take Faults.none (c.auth σ) x q m → Started (fs ++ x.mem) z := fun e =>
            started_of_kind fun k => by
              have := take_kinds z (e ▸ hz)
              omega
          cases act with
          | approve b t =>
            rw [hA.2.2, List.mem_singleton] at hz
            subst hz
            trivial
          | loc b l =>
            obtain ⟨-, r, hr, rfl⟩ := hA
            exact act_started hr z hz
          | arrive b idx =>
            obtain ⟨-, m, -, -, e⟩ := hA
            exact take e
          | inject b q m => exact take hA.2.2
          | _ => exact hA.elim
        · exact (I.made a x hx z hz).mono fun _ k => List.mem_append_right _ k
      · exact I.made a x hx z hz
  · by_cases hl : ∃ pid b, act = .loc pid b
    · obtain ⟨pid, b, rfl⟩ := hl
      obtain ⟨x, r, hx, hr, e⟩ := step_loc h
      rw [e] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact old y hy
      · obtain ⟨⟨q, m⟩, hm, rfl⟩ := List.mem_map.1 hy
        rintro fr st rfl e2
        rcases post_made hr hm with k | k
        · rw [k] at e2
          cases e2
        · obtain ⟨pub, k⟩ := I.made pid x (running_some.1 hx).1 _ k st e2
          exact ⟨{ x with mem := r.facts ++ x.mem }, pub, e ▸ add_self r hx, rfl, List.mem_append_right _ k⟩
    · rw [(step_fields h fun pid b e => hl ⟨pid, b, e⟩).1] at hy
      exact old y hy

theorem inv_reach {σ : State P A} (h : c.Reachable Faults.none σ) : Inv σ := by
  induction h with
  | refl => exact ⟨by simp [State.init], by simp [State.init]⟩
  | tail _ hs ih => exact hs.elim fun _ k => inv_step ih k

end Sent

end Gyre.Async
