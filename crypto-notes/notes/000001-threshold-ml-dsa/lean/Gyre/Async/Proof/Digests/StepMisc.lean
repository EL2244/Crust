import Gyre.Async.Proof.Digests.Vals
import Gyre.Async.Proof.Model.BasicStep
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename.StepAux
open Classical Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool}

theorem ite_map {α β : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {a : α} {b : β} {f : α → β}
    (e : q → b = f a) : (if p then some b else none) = (if q then some a else none).map f := by
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq), e hq]; rfl
  · rw [if_neg hq, if_neg fun hp => hq (h.1 hp)]; rfl

theorem proc_party : (m.proc x).party = x.party := rfl
theorem aboveMark_proc (c : Ctx K A P) (s : Sid P A) : c.aboveMark (m.proc x) s = c.aboveMark x s := by
  simp only [Ctx.aboveMark, proc, List.all_map, Function.comp_def]
  congr 1
  funext y
  cases y <;> rfl
theorem has_holds (o : Out P A) : (m.proc x).has (.holds o) = x.has (.holds o) := has_fact x (.holds o)
theorem has_ok (t : Task P A) : (m.proc x).has (.ok t) = x.has (.ok t) := has_fact x (.ok t)
theorem live_joined {s : Sid P A} {y} (h : m.c.live x s = some y) : x.joinedAt s = some y := by
  unfold Ctx.live at h
  split at h
  · exact h
  · cases h
theorem toAll_echo (s : Sid P A) (j : ℕ) (e : Entry P A) (q : P) :
    (toAll s j fun _ => .echo e).map (m.fact q) = toAll s j fun _ => .echo (onEntry m.leaf e) := by
  simp only [toAll, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply]
  split <;> rfl

theorem join_act (R : Rel m c') (s : Sid P A) :
    c'.actJoin .none (m.proc x) s = (m.c.actJoin .none x s).map (m.res x.party) := by
  have e : c'.actJoin .none (m.proc x) s = m.c.actJoin .none (m.proc x) s := by rw [R.same]; rfl
  have ec : m.c.current (m.proc x) s = m.c.current x s := current_proc x R s
  have es (j) : m.c.shareFor .none (m.proc x) s j = m.c.shareFor .none x s j := by
    simp only [Ctx.shareFor, has_holds]
    rfl
  rw [e]
  simp only [Ctx.actJoin, es, ec, approvesTask_proc, aboveMark_proc, Basic.none_apply, Bool.false_or,
    Bool.false_eq_true, if_false, proc_party]
  cases positionIn s.committee x.party with
  | none => rfl
  | some j =>
  simp only [Option.bind_some]
  cases m.c.shareFor .none x s j with
  | none => rfl
  | some sh =>
  refine ite_map Iff.rfl fun _ => ?_
  simp [res, fact, msg, framed, List.map_filterMap, Option.map_map, Function.comp_def, pay, onPay]

theorem echo_act (R : Rel m c') (s : Sid P A) (k : Dec) :
    c'.actEcho .none (m.proc x) s k = (m.c.actEcho .none x s k).map (m.res x.party) := by
  simp only [Ctx.actEcho, live_proc x R, lg_proc, Basic.none_apply, Bool.false_or, Bool.false_eq_true, if_false,
    decision_map leaf_inj]
  cases m.c.live x s with
  | none => rfl
  | some y =>
  cases Log.decision (x.lg s) s k with
  | none => rfl
  | some e =>
  refine ite_map (iff_of_eq (congrArg₂ (fun a b => (!a && b) = true) ?_ ?_)) fun _ => ?_
  · simp only [proc, List.any_map]
    congr 1
    funext z
    cases z <;> simp only [Function.comp_apply, fact, dec_onEntry]
  · cases e <;> simp only [onEntry, has_ok]
  · simp only [res, List.map_cons, List.map_nil, toAll_echo, fact]

theorem hold_act (R : Rel m c') (s : Sid P A) (k : Dec) :
    c'.actHold .none (m.proc x) s k = (m.c.actHold .none x s k).map (m.res x.party) := by
  simp only [Ctx.actHold, live_proc x R, lg_proc, Basic.none_apply, Bool.false_or, Bool.false_eq_true, if_false,
    decision_map leaf_inj]
  cases m.c.live x s with
  | none => rfl
  | some y =>
  cases Log.decision (x.lg s) s k with
  | none => rfl
  | some e =>
  have h1 : (m.proc x).has (.echoed (onEntry m.leaf e)) = x.has (.echoed e) := has_fact x (.echoed e)
  have h2 (h) : (m.proc x).has (.got s h (.echo (onEntry m.leaf e))) = x.has (.got s h (.echo e)) :=
    has_fact x (.got s h (.echo e))
  simp only [Option.map_some, Option.bind_some, h1, h2, heldDec_proc, Option.isNone_map]
  exact ite_map Iff.rfl fun _ => rfl

theorem send_act (R : Rel m c') (X : Here m x) (s : Sid P A) (l : ℕ) (y : Pay P A) :
    c'.actSend .none (m.proc x) s l (m.pay true s (position x.party s) l y) =
      (m.c.actSend .none x s l y).map (m.res x.party) := by
  have h1 : (m.proc x).has (.made s l (m.pay true s (position x.party s) l y)) = x.has (.made s l y) := has_fact x (.made s l y)
  have h2 : (m.proc x).has (.sent s l (m.pay true s (position x.party s) l y)) = x.has (.sent s l y) := has_fact x (.sent s l y)
  simp only [Ctx.actSend, live_proc x R, h1, h2, frames_proc, List.isEmpty_map, Basic.none_apply, Bool.false_or,
    Bool.false_eq_true, if_false, List.append_nil]
  cases hy : m.c.live x s with
  | none => rfl
  | some z =>
  have e : position x.party s = z.1 := X.position s z (live_joined hy)
  refine ite_map Iff.rfl fun _ => ?_
  simp only [res, List.map_cons, List.map_nil, fact, framed, e]
  cases s.party l <;> rfl

theorem result_act (R : Rel m c') (s : Sid P A) (r : ℕ) :
    c'.actResult .none (m.proc x) s r = (m.c.actResult .none x s r).map (m.res x.party) := by
  have e : c'.outcome .none (m.proc x) s r = m.c.outcome .none x s r := by
    simp only [Ctx.outcome, startedOn_proc, openedAt_proc, attemptResult_key R]
    cases x.startedOn s (.lam r) 1 with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some, shapeOn_move R]; rfl
  simp only [Ctx.actResult, live_proc x R, e]
  cases m.c.live x s with
  | none => rfl
  | some y =>
  cases m.c.outcome .none x s r with
  | none => rfl
  | some z => obtain ⟨a, _ | b⟩ := z <;> rfl

theorem signObj_proc (s : Sid P A) (b : Signed P A) (hb : onSigned m.leaf b = b) :
    Ctx.signObj (m.proc x) s b = (Ctx.signObj x s b).map (m.res x.party) := by
  have h1 : (m.proc x).has (.obj x.party b) = x.has (.obj x.party b) := by
    have := has_fact (m := m) x (.obj x.party b)
    rwa [fact, hb] at this
  simp only [Ctx.signObj, proc_party, h1]
  split
  · rfl
  · simp [res, fact, hb, toParties, List.map_filterMap, Option.map_map, Function.comp_def, msg, onMsg]

theorem out_act (R : Rel m c') (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (a : OutAct P A) :
    c'.actOut .none au' (m.proc x) a = (m.c.actOut .none au x a).map (m.res x.party) := by
  cases a with
  | give s j =>
    simp only [Ctx.actOut, Ctx.actGive, live_proc x R, gate_key R, Ctx.stepPt_none, lg_proc, decision_map leaf_inj,
      givenBy_proc, proc_party, Option.isNone_map, Basic.none_apply, Bool.false_or, Bool.false_eq_true, if_false]
    cases m.c.live x s with
    | none => rfl
    | some y =>
    cases m.c.gate .none x s .give 1 with
    | none => rfl
    | some pub =>
    cases s.party' j with
    | none => rfl
    | some q =>
    simp only [Option.map_some, Option.bind_some, giveVals_myPt R]
    refine ite_map Iff.rfl fun _ => ?_
    simp only [res, List.map_cons, List.map_nil, fact]
    split <;> rfl
  | decode s js =>
    have e : c'.actDecode .none (m.proc x) s js = m.c.actDecode .none (m.proc x) s js := by rw [R.same]; rfl
    have g : Ctx.givenVec .none (m.proc x) s = Ctx.givenVec .none x s := by
      funext h
      simp only [Ctx.givenVec, givenBy_proc, Basic.none_apply, Bool.false_eq_true, if_false]
    rw [Ctx.actOut, e]
    simp only [Ctx.actOut, Ctx.actDecode, g, decodedAt_proc]
    exact ite_map Iff.rfl fun _ => rfl
  | ack s =>
    have e : c'.actAck .none (m.proc x) s = m.c.actAck .none (m.proc x) s := by rw [R.same]; rfl
    rw [Ctx.actOut, e]
    simp only [Ctx.actOut, Ctx.actAck, decodedAt_proc, proc_party]
    cases positionIn s.hd.target x.party with
    | none => rfl
    | some j =>
    cases x.decodedAt s with
    | none => rfl
    | some v =>
    simp only [Option.bind_some]
    split
    · exact signObj_proc s _ rfl
    · rfl
  | endorse s =>
    have e : c'.mkOut = m.c.mkOut := by rw [R.same]; rfl
    have g : Ctx.reshareOpened (m.proc x) s = Ctx.reshareOpened x s := by simp only [Ctx.reshareOpened, openedAt_proc]
    simp only [Ctx.actOut, Ctx.actEndorse, live_proc x R, EncryptVals.gateFix_proc, e, g, Basic.none_apply,
      Bool.false_eq_true, if_false]
    cases m.c.live x s with
    | none => rfl
    | some y =>
    cases Ctx.gateFix .none x .noFixGate s with
    | none => rfl
    | some acks =>
    cases Ctx.reshareOpened x s with
    | none => rfl
    | some z => exact signObj_proc s _ rfl
  | holdOut o r js =>
    have h : Ctx.signedBy au' r js 0 (.out o) = Ctx.signedBy au r js 0 (.out o) := by
      simp only [Ctx.signedBy, show ∀ q, au' q (.out o) = au q (.out o) from fun q => ha q (.out o)]
    refine ite_map (iff_of_eq ?_) fun _ => rfl
    simp only [Basic.none_apply, Bool.false_eq_true, if_false, Bool.false_and, has_ok, h]
end Gyre.Async.Rename.StepAux
