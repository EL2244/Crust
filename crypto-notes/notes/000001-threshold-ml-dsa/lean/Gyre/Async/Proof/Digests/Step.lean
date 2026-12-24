import Gyre.Async.Proof.Digests.Calc
import Gyre.Async.Proof.Digests.Deal
import Gyre.Async.Proof.Digests.StepHere
import Gyre.Async.Proof.Digests.StepMisc
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename
open Classical Gyre.Async.Rename.Mv Gyre.Async.Rename.StepAux
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool}
variable {σ : State P A}
theorem act_key (R : Rel m c') (X : Here m x) (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (b) :
    c'.act .none au' (m.proc x) (m.local x.party b) = (m.c.act .none au x b).map (m.res x.party) := by
  cases b with
  | deal a => exact deal_key R X ha a
  | arith a => exact calc_key R X ha a
  | attempts a => cases a; exact result_act R _ _
  | out a => exact out_act R ha a
  | join s => exact join_act R s
  | echo s k => exact echo_act R s k
  | hold s k => exact hold_act R s k
  | send s l y => exact send_act R X s l y
theorem here_of_reach (R : Rel m c') (hr : m.c.Reachable .none σ) (hx : x ∈ σ.procs) : Here m x :=
  here_of_reach' R.ok hr hx

namespace StepAux
theorem pay_corrupt {s : Sid P A} {src : ℕ} (h : m.c.honest s src = false) (dst : ℕ) (y : Pay P A) :
    m.pay false s src dst y = onPay m.leaf y := by
  have hw : m.whole false = id := rfl
  cases y with
  | deal H k it => simp only [pay, onPay, Alg.key_other (m := m) (s := s) (i := src) (l := dst) (fun e => by simp [At, h] at e)]
  | help j b k lf =>
    simp only [pay, onPay, hw, id, Alg.k0_other (m := m) (s := s) (i := j) (l := src) (fun e => by simp [At, h] at e)]
  | answer b D ls => simp only [pay, onPay, hw, List.map_id]
  | complaint j b ls => simp only [pay, onPay, hw, List.map_id]
  | _ => rfl

theorem takeFrame_key (R : Rel m c') (X : Here m x) (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (q : P)
    (fr : Frame P A) : c'.takeFrame .none au' (m.proc x) q
      { fr with pay := m.pay (m.c.honest fr.sid fr.src) fr.sid fr.src fr.dst fr.pay } =
      (m.c.takeFrame .none au x q fr).map (m.fact x.party) := by
  obtain ⟨s, src, sl, dst, dl, y⟩ := fr
  simp only [Ctx.takeFrame, live_proc x R, Basic.none_apply, Bool.false_or]
  split
  swap
  · rfl
  rename_i hc
  have e : position x.party s = dst := by
    simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨z, hz, h1, -⟩, -⟩, -⟩ := hc
    exact (X.position s z (live_joined hz)).trans h1
  have hn := pay_name (m := m) (m.c.honest s src) s src dst y
  cases y
  case stmt st =>
    simp only [pay, onPay, stmtOk_on leaf_inj .none ha, show (onStmt m.leaf st).b = st.b from rfl]
    split <;> rfl
  case deal H k it =>
    simp only [pay] at hn
    have hi (o : Option (Header P A)) : o.map (onHd m.leaf) = some (onHd m.leaf H) ↔ o = some H :=
      (Option.map_injective (onHd_injective leaf_inj)).eq_iff (b := some H)
    simp only [pay, hn, frame_proc, Option.isNone_map, Pay.dealerHd, show (onHd m.leaf H).b = H.b from rfl, firstHd_proc,
      hi]
    split_ifs <;> simp only [List.map_cons, List.map_nil, fact, pay, e]
  all_goals
    simp only [pay, onPay] at hn
    simp only [pay, onPay, hn, frame_proc, Option.isNone_map, Pay.dealerHd]
    split_ifs <;> simp only [List.map_cons, List.map_nil, fact, pay, onPay]

theorem takeGive_key (R : Rel m c') (q : P) (s : Sid P A) (j : ℕ) (v : Share A) :
    c'.takeGive .none (m.proc x) q s j v = (m.c.takeGive .none x q s j v).map (m.fact x.party) := by
  have h (p q : Prop) [Decidable p] [Decidable q] (e : p ↔ q) (y : Fact P A) (hy : m.fact x.party y = y) :
      (if p then [y] else []) = (if q then [y] else []).map (m.fact x.party) := by
    by_cases hq : q
    · rw [if_pos hq, if_pos (e.2 hq), List.map_singleton, hy]
    · rw [if_neg hq, if_neg fun hp => hq (e.1 hp)]; rfl
  simp only [Ctx.takeGive, current_proc x R, approvesTask_proc, givenBy_proc]
  exact h _ _ Iff.rfl _ rfl

theorem running_state (pid : ℕ) : (m.state σ).running pid = (σ.running pid).map m.proc := by
  simp only [State.running, state, List.getElem?_map]
  cases σ.procs[pid]? with
  | none => rfl
  | some y => by_cases h : y.up = true <;> simp [Option.filter, h, proc]

theorem add_state (pid : ℕ) (r : Res P A) :
    (m.state σ).add pid (m.proc x) (m.res x.party r) = m.state (σ.add pid x r) := by
  simp only [State.add, state, res, List.map_set, List.map_append, List.map_map, Function.comp_def, proc]

theorem auth_state (R : Rel m c') (σ : State P A) (q : P) (b : Signed P A) :
    c'.auth (m.state σ) q (onSigned m.leaf b) = m.c.auth σ q b := by
  have ec : c'.cor = m.c.cor := by rw [R.same]; rfl
  simp only [Ctx.auth, ec, state, List.any_map, Function.comp_def, (onSigned_injective leaf_inj).eq_iff]
end StepAux

theorem step_key (R : Rel m c') (hr : m.c.Reachable .none σ) (a : Act P A) :
    c'.step .none (m.act σ a) (m.state σ) = (m.c.step .none a σ).map m.state := by
  have X : ∀ {pid x}, σ.running pid = some x → Here m x := fun h =>
    here_of_reach R hr (List.mem_of_getElem? (Basic.running_some.1 h).1)
  have ha := auth_state R σ
  have ec : c'.cor = m.c.cor := by rw [R.same]; rfl
  cases a with
  | start p life =>
    simp only [Mv.act, Ctx.step, ec, Basic.none_apply, Bool.false_eq_true, if_false]
    split_ifs
    · rfl
    · simp only [state, Option.map_some, List.map_append, List.length_map]
      rfl
  | stop pid =>
    simp only [Mv.act, Ctx.step, running_state, Option.map_map, Function.comp_def]
    simp only [state, List.map_set]
    rfl
  | approve pid t =>
    have e : c'.mayApprove t = m.c.mayApprove t := by rw [R.same]; cases t <;> rfl
    simp only [Mv.act, Ctx.step, running_state, e, Ctx.looseCommittee_none]
    cases σ.running pid with
    | none => rfl
    | some y => exact ite_map Iff.rfl fun _ => add_state (x := y) pid { facts := [.ok t] }
  | loc pid b =>
    simp only [Mv.act, Ctx.step, running_state]
    cases hy : σ.running pid with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some, Option.elim_some]
      rw [act_key R (X hy) ha b, Option.map_map, Option.map_map]
      exact congrArg (Option.map · _) (funext fun r => add_state pid r)
  | arrive pid idx =>
    simp only [Mv.act, Ctx.step, running_state]
    cases hy : σ.running pid with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some, state, List.getElem?_map]
      cases hz : σ.net[idx]? with
      | none => rfl
      | some z =>
        obtain ⟨w, hw, hp, -⟩ := Basic.net_reach m.c σ hr z (List.mem_of_getElem? hz)
        have hq : m.c.cor z.p = false := hp ▸ Basic.proc_honest m.c .none hr (List.mem_of_getElem? hw)
        refine ite_map Iff.rfl fun _ => Eq.trans ?_ (add_state (x := y) pid _)
        refine congrArg (fun l => (m.state σ).add pid (m.proc y) { facts := l }) ?_
        dsimp only
        cases z.x.2 with
        | obj q b => rfl
        | give s j v => exact takeGive_key R ..
        | frame fr =>
          by_cases hs : fr.sid.party fr.src = some z.p
          · have := takeFrame_key R (X hy) ha z.p fr
            rw [show m.c.honest fr.sid fr.src = true by simp [Ctx.honest, hs, hq]] at this
            exact this
          · simp [msg, Ctx.take, Ctx.takeFrame, hs]
  | inject pid q y =>
    simp only [Mv.act, Ctx.step, running_state, ec]
    cases hz : σ.running pid with
    | none => rfl
    | some z =>
      refine ite_map Iff.rfl fun hc => Eq.trans ?_ (add_state (x := z) pid _)
      refine congrArg (fun l => (m.state σ).add pid (m.proc z) { facts := l }) ?_
      cases y with
      | obj q' b => rfl
      | give s j v => exact takeGive_key R ..
      | frame fr =>
        have hq : m.c.cor q = true := by simpa using hc
        by_cases hs : fr.sid.party fr.src = some q
        · have := takeFrame_key R (X hz) ha q fr
          have hh : m.c.honest fr.sid fr.src = false := by simp [Ctx.honest, hs, hq]
          rw [hh, pay_corrupt hh] at this
          exact this
        · simp [onMsg, Ctx.take, Ctx.takeFrame, hs]
  | read pid w e =>
    simp only [Mv.act, Ctx.step, running_state]
    cases σ.running pid with
    | none => rfl
    | some y =>
      refine ite_map (iff_of_eq (congrArg (fun b => (_ || b) = true) (valid_key R ha w _ e))) fun _ => ?_
      simp only [state, List.map_set, proc]
      congr 3
      funext w'
      split_ifs <;> simp
end Gyre.Async.Rename
