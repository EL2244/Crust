import Gyre.Async.Quantum.Proof.Hashed.KeepFacts
open Gyre.Async.Rename
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Keep
open Gyre.Async Function Gyre.Async.Hashed.Opn
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {O : Opn P A}
  {c c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool} [Inj O]
theorem aboveMark_proc (c : Ctx K A P) (s : Sid P A) : c.aboveMark (O.proc x) s = c.aboveMark x s := by
  simp only [Ctx.aboveMark, Opn.proc, List.all_map, Function.comp_def]
  congr 1
  funext y
  cases y <;> rfl
theorem has_holds (o : Out P A) : (O.proc x).has (.holds o) = x.has (.holds o) := has_fact x (.holds o)
theorem signObj_proc (s : Sid P A) (b : Signed P A) (hb : O.signed b = b) :
    Ctx.signObj (O.proc x) s b = (Ctx.signObj x s b).map (O.res x.party) := by
  have h1 : (O.proc x).has (.obj x.party b) = x.has (.obj x.party b) := by
    have := has_fact (O := O) x (.obj x.party b)
    rwa [Opn.fact, hb] at this
  simp only [Ctx.signObj, proc_party, h1]
  split
  · rfl
  · simp [Opn.res, Opn.fact, hb, toParties, List.map_filterMap, Option.map_map, Function.comp_def, Opn.msg, Opn.msg]
theorem about_ne (a b : List (Option (Say P A))) :
    a.map (·.map (say O)) ≠ b.map (·.map (say O)) ↔ a ≠ b :=
  not_congr (List.map_injective_iff.2 (Option.map_injective say_inj)).eq_iff
variable (R : O.Rel c c')
include R
theorem join_act {F : Faults} (hF : F = .none ∨ F = .only .joinAnyShare) (s : Sid P A) :
    c'.actJoin F (O.proc x) s = (c.actJoin F x s).map (O.res x.party) := by
  have e : c'.actJoin F (O.proc x) s = c.actJoin F (O.proc x) s := by rw [R.same]; rfl
  have ec : c.current (O.proc x) s = c.current x s := current_proc x c c s
  have es (j) : c.shareFor F (O.proc x) s j = c.shareFor F x s j := by
    simp only [Ctx.shareFor, has_holds]
    rfl
  have f1 : F .joinAnyPosition = false := by rcases hF with rfl | rfl <;> rfl
  rw [e]
  simp only [Ctx.actJoin, es, ec, approvesTask_proc, aboveMark_proc, has_ok, f1, Bool.false_eq_true, if_false, proc_party]
  cases positionIn s.committee x.party with
  | none => rfl
  | some j =>
  simp only [Option.bind_some]
  cases c.shareFor F x s j with
  | none => rfl
  | some sh =>
  refine ite_map Iff.rfl fun _ => ?_
  simp [Opn.res, Opn.fact, Opn.msg, framed, List.map_filterMap, Option.map_map, comp_def, Opn.pay]
theorem echo_act (s : Sid P A) (k : Dec) :
    c'.actEcho .none (O.proc x) s k = (c.actEcho .none x s k).map (O.res x.party) := by
  simp only [Ctx.actEcho, live_proc x c c', lg_proc, off, Bool.false_or, Bool.false_eq_true, if_false,
    decision_map]
  cases c.live x s with
  | none => rfl
  | some y =>
  cases Log.decision (x.lg s) s k with
  | none => rfl
  | some e =>
  refine ite_map (iff_of_eq (congrArg₂ (fun a b => (!a && b) = true) ?_ ?_)) fun _ => ?_
  · simp only [Opn.proc, List.any_map]
    congr 1
    funext z
    cases z <;> simp only [Function.comp_apply, Opn.fact, entry_dec]
  · cases e <;> simp only [Opn.entry, has_ok]
  · simp only [Opn.res, List.map_cons, List.map_nil, all_echo, Opn.fact]
theorem hold_act (s : Sid P A) (k : Dec) :
    c'.actHold .none (O.proc x) s k = (c.actHold .none x s k).map (O.res x.party) := by
  simp only [Ctx.actHold, live_proc x c c', lg_proc, off, Bool.false_or, Bool.false_eq_true, if_false,
    decision_map]
  cases c.live x s with
  | none => rfl
  | some y =>
  cases Log.decision (x.lg s) s k with
  | none => rfl
  | some e =>
  have h1 : (O.proc x).has (.echoed (O.entry e)) = x.has (.echoed e) := has_fact x (.echoed e)
  have h2 (h) : (O.proc x).has (.got s h (.echo (O.entry e))) = x.has (.got s h (.echo e)) :=
    has_fact x (.got s h (.echo e))
  simp only [Option.map_some, Option.bind_some, h1, h2, heldDec_proc, Option.isNone_map]
  exact ite_map Iff.rfl fun _ => rfl
theorem send_act (X : Positioned x) (s : Sid P A) (l : ℕ) (y : Pay P A) :
    c'.actSend .none (O.proc x) s l (O.pay s (Mv.position x.party s) y) =
      (c.actSend .none x s l y).map (O.res x.party) := by
  have h1 : (O.proc x).has (.made s l (O.pay s (Mv.position x.party s) y)) = x.has (.made s l y) := has_fact x (.made s l y)
  have h2 : (O.proc x).has (.sent s l (O.pay s (Mv.position x.party s) y)) = x.has (.sent s l y) := has_fact x (.sent s l y)
  simp only [Ctx.actSend, live_proc x c c', h1, h2, frames_proc, List.isEmpty_map, off, Bool.false_or,
    Bool.false_eq_true, if_false, List.append_nil]
  cases hy : c.live x s with
  | none => rfl
  | some z =>
  have e : Mv.position x.party s = z.1 := X s z (live_joined hy)
  refine ite_map Iff.rfl fun _ => ?_
  simp only [Opn.res, List.map_cons, List.map_nil, Opn.fact, framed, e]
  cases s.party l <;> rfl
theorem result_act (s : Sid P A) (r : ℕ) :
    c'.actResult .none (O.proc x) s r = (c.actResult .none x s r).map (O.res x.party) := by
  have e : c'.outcome .none (O.proc x) s r = c.outcome .none x s r := by
    simp only [Ctx.outcome, startedOn_proc, openedAt_proc, attemptResult_eq R]
    cases x.startedOn s (.lam r) 1 with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some, shapeOn_pub R]; rfl
  simp only [Ctx.actResult, live_proc x c c', e]
  cases c.live x s with
  | none => rfl
  | some y =>
  cases c.outcome .none x s r with
  | none => rfl
  | some z => obtain ⟨a, _ | b⟩ := z <;> rfl
theorem out_act (ha : ∀ q b, au' q (O.signed b) = au q b) (a : OutAct P A) :
    c'.actOut .none au' (O.proc x) a = (c.actOut .none au x a).map (O.res x.party) := by
  cases a with
  | give s j =>
    simp only [Ctx.actOut, Ctx.actGive, live_proc x c c', gate_proc R, Ctx.stepPt_none, lg_proc, decision_map,
      givenBy_proc, proc_party, Option.isNone_map, off, Bool.false_or, Bool.false_eq_true, if_false]
    cases c.live x s with
    | none => rfl
    | some y =>
    cases c.gate .none x s .give 1 with
    | none => rfl
    | some pub =>
    cases s.party' j with
    | none => rfl
    | some q =>
    simp only [Option.map_some, Option.bind_some, giveVals_pub R s _ (myPt_proc R s)]
    refine ite_map Iff.rfl fun _ => ?_
    simp only [Opn.res, List.map_cons, List.map_nil, Opn.fact]
    split <;> rfl
  | decode s js =>
    have e : c'.actDecode .none (O.proc x) s js = c.actDecode .none (O.proc x) s js := by rw [R.same]; rfl
    have g : Ctx.givenVec .none (O.proc x) s = Ctx.givenVec .none x s := by
      funext h
      simp only [Ctx.givenVec, givenBy_proc, off, Bool.false_eq_true, if_false]
    rw [Ctx.actOut, e]
    simp only [Ctx.actOut, Ctx.actDecode, g, decodedAt_proc]
    exact ite_map Iff.rfl fun _ => rfl
  | ack s =>
    have e : c'.actAck .none (O.proc x) s = c.actAck .none (O.proc x) s := by rw [R.same]; rfl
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
    have e : c'.mkOut = c.mkOut := by rw [R.same]; rfl
    have g : Ctx.reshareOpened (O.proc x) s = Ctx.reshareOpened x s := by simp only [Ctx.reshareOpened, openedAt_proc]
    simp only [Ctx.actOut, Ctx.actEndorse, live_proc x c c', gateFix_proc, e, g, off,
      Bool.false_eq_true, if_false]
    cases c.live x s with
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
    simp only [off, Bool.false_eq_true, if_false, Bool.false_and, has_ok, h]
theorem state_key (X : Positioned x) (ha : ∀ q b, au' q (O.signed b) = au q b) (s : Sid P A)
    (b : ℕ) (left undone : List ℕ) :
    c'.actState .none au' (O.proc x) s b left undone = (c.actState .none au x s b left undone).map (O.res x.party) := by
  unfold Ctx.actState
  rw [live_proc x c c']
  cases hy : c.live x s with
  | none => rfl
  | some y =>
    have hj : Mv.position x.party s = y.1 := X s y (live_joined hy)
    simp only [Option.bind_some, dealtHd_proc, Option.isSome_map, lg_proc, decision_map, Option.isNone_map, stmt_count,
      lastSaid_proc, aboutNow_proc ha, lagged_map, Option.map_map, comp_def, Option.all_map]
    refine ite_map ?_ fun hc => ?_
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true]
      refine and_congr Iff.rfl (forall_congr' fun old => forall_congr' fun _ => ?_)
      simp only [stmt_eq, about_ne]
    · simp only [Opn.res, List.map_cons, List.map_nil, Opn.fact, toAll_fact _ _ _ hj, Opn.signed]
      rfl
theorem ask_key (X : Positioned x) (ha : ∀ q b, au' q (O.signed b) = au q b) (s : Sid P A) (b i : ℕ) :
    c'.actAsk .none au' (O.proc x) s b i = (c.actAsk .none au x s b i).map (O.res x.party) := by
  unfold Ctx.actAsk
  rw [live_proc x c c']
  cases hy : c.live x s with
  | none => rfl
  | some y =>
    have hj : Mv.position x.party s = y.1 := X s y (live_joined hy)
    simp only [Option.bind_some, firstHd_proc]
    cases x.firstHd s b i with
    | none => rfl
    | some H =>
      simp only [Option.map_some, Option.bind_some, countsGood_proc ha, goodCount_proc ha, madeTo_proc]
      refine ite_map Iff.rfl fun _ => ?_
      simp only [Opn.res, List.map_cons, List.map_nil, toPosition_fact _ _ _ hj]
      rfl
theorem help_key (X : Positioned x) (s : Sid P A) (b i : ℕ) :
    c'.actHelp .none (O.proc x) s b i = (c.actHelp .none x s b i).map (O.res x.party) := by
  unfold Ctx.actHelp
  rw [live_proc x c c']
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  have hj : Mv.position x.party s = y.1 := X s y (live_joined hy)
  simp only [Option.bind_some, countedHere_proc]
  cases Ctx.countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  have hw : ∀ (z : Proc P A) (G : Header P A), Ctx.helpWith .none z s b i G = z.goodOn s i G := fun _ _ => rfl
  simp only [Option.map_some, Option.bind_some, hw, goodOn_proc]
  cases x.goodOn s i H with
  | none => rfl
  | some g =>
  have hf : (O.proc x).has (.failed s b i q) = x.has (.failed s b i q) := has_fact x (.failed s b i q)
  simp only [Option.bind_some, hf, madeTo_proc, mkLeaf_eq R]
  refine ite_map Iff.rfl fun _ => ?_
  simp only [Opn.res, List.map_map, List.map_nil, comp_def, toPosition_fact _ _ _ hj]
  rfl
theorem helped_key (s : Sid P A) (b i : ℕ) (js : List ℕ) :
    c'.actHelped .none (O.proc x) s b i js = (c.actHelped .none x s b i js).map (O.res x.party) := by
  have hr : ∀ r, Ctx.relayFrom (O.proc x) s b i r = Ctx.relayFrom x s b i r := fun r => by
    simp only [Ctx.relayFrom, frame_proc]
    cases x.frame s r (23, none, b, i) with
    | none => rfl
    | some p => cases p <;> rfl
  unfold Ctx.actHelped
  rw [live_proc x c c']
  cases c.live x s with
  | none => rfl
  | some y =>
  simp only [Option.bind_some, countedHere_proc]
  cases Ctx.countedHere .none x s b i with
  | none => rfl
  | some H =>
  simp only [Option.map_some, Option.bind_some, hr, ptsOn_proc, Ctx.onHeld, prevFor_proc R, layout_eq R, cols_eq R,
    onDeg_eq R, fromSlices_eq R, hd_prev, hd_b]
  exact ite_map Iff.rfl fun _ => rfl
end Gyre.Async.Hashed.Keep
