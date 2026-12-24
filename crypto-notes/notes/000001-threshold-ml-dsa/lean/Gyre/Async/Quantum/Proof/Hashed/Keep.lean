import Gyre.Async.Quantum.Proof.Hashed.KeepCalc
import Gyre.Async.Quantum.Proof.Hashed.KeepMisc
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Keep
open Gyre.Async Function Gyre.Async.Hashed.Opn
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {O : Opn P A}
  {c c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool} {σ : State P A} [Inj O]
theorem fixOk_key (ha : ∀ q b, au' q (O.signed b) = au q b) (F : Faults) (s : Sid P A) (acks : Acks A) :
    Ctx.fixOk F au' s acks = Ctx.fixOk F au s acks := by
  unfold Ctx.fixOk
  congr 1
  congr 1
  funext y
  congr 1
  funext p
  have h1 := ha p (.ack s y.2.1 y.2.2)
  simp only [Opn.signed] at h1
  rw [h1]
  cases s.out with
  | none => rfl
  | some o =>
    have h2 := ha p (.ack o.sid y.2.1 y.2.2)
    simp only [Opn.signed] at h2
    simp only [Option.any_some, h2]
theorem valid_key (R : O.Rel c c') (ha : ∀ q b, au' q (O.signed b) = au q b) (w) (lg : Log P A) (e) :
    c'.valid .none au' w (lg.map (O.entry)) (O.entry e) = c.valid .none au w lg e := by
  have hc : c'.maxAttemptSets = c.maxAttemptSets := by rw [R.same]; rfl
  cases e with
  | opn s => rfl
  | cls s => rfl
  | msg s j mm => simp only [Opn.entry, Ctx.valid, isOpen_map, decision_map, Option.isNone_map, hc]
  | fix s acks => simp only [Opn.entry, Ctx.valid, isOpen_map, decision_map, Option.isNone_map, fixOk_key ha]
  | cert o js =>
    have hs : ∀ p, au' p (.out o) = au p (.out o) := fun p => ha p (.out o)
    simp only [Opn.entry, Ctx.valid, isOpen_map, Ctx.signedBy, hs]
  | deal s b sts =>
    simp only [Opn.entry, Ctx.valid, isOpen_map, decision_map, Option.isNone_map, Option.isSome_map, counted_sts,
      List.length_map]
    congr 2
    · simp only [Opn.sts, List.map_map, Function.comp_def]
    · simp only [Opn.sts, List.all_map, Function.comp_def]
      congr 1
      funext z
      exact stmtOk_stmt .none ha s b z.1 z.2
theorem takeFrame_key (ha : ∀ q b, au' q (O.signed b) = au q b) (q : P) (fr : Frame P A) :
    c'.takeFrame .none au' (O.proc x) q { fr with pay := O.pay fr.sid fr.src fr.pay } =
      (c.takeFrame .none au x q fr).map (O.fact x.party) := by
  obtain ⟨s, src, sl, dst, dl, y⟩ := fr
  simp only [Ctx.takeFrame, live_proc x c c', off, Bool.false_or]
  split
  swap
  · rfl
  have hn := pay_name (O := O) s src y
  cases y
  case stmt st =>
    simp only [Opn.pay, stmtOk_stmt .none ha, stmt_b]
    split <;> rfl
  case deal =>
    rename_i H k it _
    simp only [Opn.pay] at hn
    have hi (o : Option (Header P A)) : o.map O.hd = some (O.hd H) ↔ o = some H :=
      (Option.map_injective hd_inj).eq_iff (b := some H)
    simp only [Opn.pay, hn, frame_proc, Option.isNone_map, Pay.dealerHd, hd_b, firstHd_proc, hi]
    split_ifs <;> simp only [List.map_cons, List.map_nil, Opn.fact, Opn.pay]
  all_goals
    simp only [Opn.pay] at hn
    simp only [Opn.pay, hn, frame_proc, Option.isNone_map, Pay.dealerHd]
    split_ifs <;> simp only [List.map_cons, List.map_nil, Opn.fact, Opn.pay]
theorem takeGive_key (q : P) (s : Sid P A) (j : ℕ) (v : Share A) :
    c'.takeGive .none (O.proc x) q s j v = (c.takeGive .none x q s j v).map (O.fact x.party) := by
  have h (p q : Prop) [Decidable p] [Decidable q] (e : p ↔ q) (y : Fact P A) (hy : O.fact x.party y = y) :
      (if p then [y] else []) = (if q then [y] else []).map (O.fact x.party) := by
    by_cases hq : q
    · rw [if_pos hq, if_pos (e.2 hq), List.map_singleton, hy]
    · rw [if_neg hq, if_neg fun hp => hq (e.1 hp)]; rfl
  simp only [Ctx.takeGive, current_proc x c c', approvesTask_proc, givenBy_proc]
  exact h _ _ Iff.rfl _ rfl
theorem running_state (pid : ℕ) : (O.state σ).running pid = (σ.running pid).map O.proc := by
  simp only [State.running, Opn.state, List.getElem?_map]
  cases σ.procs[pid]? with
  | none => rfl
  | some y => by_cases h : y.up = true <;> simp [Option.filter, h, Opn.proc]
theorem add_state (pid : ℕ) (r : Res P A) :
    (O.state σ).add pid (O.proc x) (O.res x.party r) = O.state (σ.add pid x r) := by
  simp only [State.add, Opn.state, Opn.res, List.map_set, List.map_append, List.map_map, Function.comp_def, Opn.proc]
theorem auth_state (R : O.Rel c c') (σ : State P A) (q : P) (b : Signed P A) :
    c'.auth (O.state σ) q (O.signed b) = c.auth σ q b := by
  have ec : c'.cor = c.cor := by rw [R.same]; rfl
  simp only [Ctx.auth, ec, Opn.state, List.any_map, Function.comp_def, signed_inj.eq_iff]
theorem take_msg (ha : ∀ q b, au' q (O.signed b) = au q b) (q : P) (y : Msg P A) :
    c'.take .none au' (O.proc x) q (O.msg y) = (c.take .none au x q y).map (O.fact x.party) := by
  cases y with
  | frame fr => exact takeFrame_key ha q fr
  | give s j v => exact takeGive_key q s j v
  | obj q b => rfl
theorem act_key (R : O.Rel c c') {F b} (hF : F = .none ∨ F = .only .joinAnyShare ∧ ∃ s, b = .join s)
    (ha : ∀ q y, au' q (O.signed y) = au q y) (X : Positioned x) (hb : ¬ Changed b) :
    c'.act F au' (O.proc x) (O.local x.party b) = (c.act F au x b).map (O.res x.party) := by
  obtain rfl | ⟨rfl, s, rfl⟩ := hF
  swap
  · exact join_act R (.inr rfl) s
  cases b with
  | deal a =>
    cases a with
    | state s b l u => exact state_key R X ha s b l u
    | ask s b i => exact ask_key R X ha s b i
    | help s b i => exact help_key R X s b i
    | helped s b i js => exact helped_key R s b i js
    | _ => exact (hb trivial).elim
  | arith a => exact calc_key (au := au) (au' := au') R X a hb
  | attempts a => cases a; exact result_act R _ _
  | out a => exact out_act R ha a
  | join s => exact join_act R (.inl rfl) s
  | echo s k => exact echo_act R s k
  | hold s k => exact hold_act R s k
  | send s l y => exact send_act R X s l y
theorem step_key (R : O.Rel c c') (σ : State P A) (a : Act P A) (h : ∀ pid b, a ≠ .loc pid b) :
    c'.step .none (O.act σ a) (O.state σ) = (c.step .none a σ).map O.state := by
  have ha := auth_state R σ
  have ec := cor_eq R
  cases a with
  | start p life =>
    simp only [Opn.act, Ctx.step, ec, off, Bool.false_eq_true, if_false]
    split_ifs
    · rfl
    · simp only [Opn.state, Option.map_some, List.map_append, List.length_map]
      rfl
  | stop pid =>
    simp only [Opn.act, Ctx.step, running_state, Option.map_map, comp_def]
    simp only [Opn.state, List.map_set]
    rfl
  | approve pid t =>
    have e : c'.mayApprove t = c.mayApprove t := by rw [R.same]; cases t <;> rfl
    simp only [Opn.act, Ctx.step, running_state, e, Ctx.looseCommittee_none]
    cases σ.running pid with
    | none => rfl
    | some y => exact ite_map Iff.rfl fun _ => add_state (x := y) pid { facts := [.ok t] }
  | loc pid b => exact (h _ _ rfl).elim
  | arrive pid idx =>
    simp only [Opn.act, Ctx.step, running_state]
    cases σ.running pid with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some, Opn.state, List.getElem?_map]
      cases σ.net[idx]? with
      | none => rfl
      | some z =>
        refine ite_map Iff.rfl fun _ => Eq.trans ?_ (add_state (x := y) pid _)
        exact congrArg (fun l => (O.state σ).add pid (O.proc y) { facts := l }) (take_msg ha z.p z.x.2)
  | inject pid q y =>
    simp only [Opn.act, Ctx.step, running_state, ec]
    cases σ.running pid with
    | none => rfl
    | some z =>
      refine ite_map Iff.rfl fun _ => Eq.trans ?_ (add_state (x := z) pid _)
      exact congrArg (fun l => (O.state σ).add pid (O.proc z) { facts := l }) (take_msg ha q y)
  | read pid w e =>
    simp only [Opn.act, Ctx.step, running_state]
    cases σ.running pid with
    | none => rfl
    | some y =>
      refine ite_map (iff_of_eq (congrArg (fun b => (_ || b) = true) (valid_key R ha w _ e))) fun _ => ?_
      simp only [Opn.state, List.map_set, Opn.proc]
      congr 3
      funext w'
      split_ifs <;> simp
end Gyre.Async.Hashed.Keep
namespace Gyre.Async.Hashed
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
theorem keeps : Keeps K A P := fun _ _ _ R => have := Keep.inj_of R
  ⟨fun _ _ _ _ _ hF ha X hb => Keep.act_key R hF ha X hb, Keep.auth_state R, fun _ pid _ r => Keep.add_state pid r,
    Keep.step_key R⟩
end Gyre.Async.Hashed
