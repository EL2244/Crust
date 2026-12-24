import Gyre.Async.Witness.Control.EndsFour
import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def toSixFour : List (St → List Ac) := toSignFour ++ [fun σ => each fun a => [ar a (.showPts (ssFour σ) (.w 0))]]

def kingOne (as : List ℕ) (e : Z) (js : List ℕ) : List (St → List Ac) :=
  [fun σ => as.flatMap fun a =>
      [ar a (.showDec (ssFour σ) (.w 0) [1, 2, 3] 1), ar a (.toKings (ssFour σ) (.psi 0))],
    fun σ =>
      let vec := fun h => ((σ.procs[0]?).bind fun x => x.vecOf (ssFour σ) h (10, some (.psi 0), 1, 0)).getD []
      [fourSends σ 0 (.toKing (.psi 0) (List.zipWith (fun v2 v3 => 2 * v3 - v2 + e) (vec 2) (vec 3))),
        ar 0 (.king (ssFour σ) (.psi 0) js 1)]]

def kingOffB (σ : St) (unstarted : Bool) : Bool :=
  frameB σ fun p fr => match fr.pay with
    | .fromKing st _ xs => decide (st = .psi 0) && σ.procs.all fun x => decide (x.party ≠ p) || x.mem.all fun z =>
      match z with
        | .used s st' _ pub => !decide (st' = st ∧ s = fr.sid) || (!unstarted && decide (xs ≠
            kingVec s.f (ctxSigns.stepVals Faults.none s pub st (ctxSigns.truePt s 0)) fr.src))
        | _ => true
    | _ => false

theorem not_attemptsInTurn_of_king {σ : St} {b : Bool} (h : kingOffB σ b = true) :
    ¬ ctxSigns.AttemptsInTurn Faults.none σ := by
  intro hT
  obtain ⟨y, hy, fr, e, h⟩ := frameB_sound h
  split at h
  · next st run xs hp =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨x, hx, hq, pub, hu, hf⟩ := hT.2 y hy fr (.psi 0) e (by rw [hp]; rfl) (by simp [Step.attemptNo])
    have k := List.all_eq_true.1 h x hx
    rw [decide_eq_false (not_not.2 hq), Bool.false_or] at k
    simp only [Ctx.FrameOn, hp] at hf
    simpa [hf] using List.all_eq_true.1 k _ hu
  · cases h

theorem attemptsInTurn_needs_start : ctxSigns.Fails (Faults.only .readUnstarted) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_run goodR preFreeR (ps := toSixFour ++ kingOne [1, 2] 0 [2, 3, 4]) (t := fun σ => kingOffB σ true)
    (by decide +kernel) fun _ => not_attemptsInTurn_of_king

theorem attemptsInTurn_needs_degree : ctxSigns.Fails (Faults.only .decodeAnyDegree) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_run goodR preFreeR (ps := toSixFour ++ kingOne [0, 1, 2] 1 [4, 1, 2]) (t := fun σ => kingOffB σ false)
    (by decide +kernel) fun _ => not_attemptsInTurn_of_king

theorem anyStep_six : playK ctxSigns (Faults.only .secondRunAnyStep)
    (toSignE ++ [fun σ => each fun a => [ar a (.fallback (ssE σ))]] ++ dealingNo 2 ssE ++
      [fun σ => [ar 0 (.mulSend (ssE σ) (.w 0) [1, 5, 9])]]) State.init (fun σ => noLuckIn ctxSigns σ &&
      ((frameB σ fun _ fr => match fr.pay with
        | .mulVec st .. => decide (st = .w 0)
        | _ => false) && usedB σ fun _ st pub => decide (st = .w 0 ∧ pub.deals.length = 2))) = true := by
  decide +kernel

theorem attemptsInTurn_needs_multiply :
    ctxSigns.Fails (Faults.only .secondRunAnyStep) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_run goodR preFreeR anyStep_six fun _ h hT => by
    obtain ⟨y, hy, fr, e, h⟩ := frameB_sound (Bool.and_eq_true_iff.1 h).1
    split at h
    · next st xs salt hp =>
      obtain rfl := of_decide_eq_true h
      obtain ⟨x, -, -, pub, -, hf⟩ := hT.2 y hy fr (.w 0) e (by rw [hp]; rfl) (by simp [Step.attemptNo])
      simp only [Ctx.FrameOn, hp] at hf
    · cases h

theorem attemptsInTurn_needs_oneDeal :
    ctxSigns.Fails (Faults.only .secondRunAnyStep) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_run goodR preFreeR anyStep_six fun _ h hT => by
    obtain ⟨s, st, run, pub, hu, h⟩ := usedB_sound (Bool.and_eq_true_iff.1 h).2
    obtain ⟨rfl, hl⟩ := of_decide_eq_true h
    rw [(hT.1 s _ run pub 0 hu rfl).1] at hl
    cases hl

end Wit

end Gyre.Async
