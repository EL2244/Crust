import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def noResultB (σ : St) : Bool :=
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .result .. => false
    | _ => true

theorem oneSignature_of_noResult {σ : St} (h : noResultB σ = true) : σ.OneSignature := by
  rintro s j sg sg' ⟨x, hx, hy⟩ -
  exact absurd (List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hy) (by simp)

def notFirst (c : Ctx Z Z ℕ) (s : Sd) (η : Shape) (pub : Pub ℕ Z) (st : Step) (r : ℕ) : Bool :=
  decide (st = .lam r) && c.acceptedAttempt s η (valsAt pub.vals) r && !c.firstAccepted s η (valsAt pub.vals) r

theorem each_run : playK ctxSigns (Faults.only .showEachAccepted)
    (toSignE ++ attemptSetTests ssE [0, 1] ++ showsEight 0 ++ showsEight 1) State.init (fun σ => noLuckIn ctxSigns σ &&
      (twoSignedB ctxSigns σ 0 1 && noResultB σ && turnB ctxSigns σ (notFirst ctxSigns))) = true := by
  decide +kernel

theorem oneSignedAttempt_needs_first :
    ctxSigns.Fails (Faults.only .showEachAccepted) (ctxSigns.OneSignedAttempt Faults.none) :=
  fails_of_run goodR preFreeR each_run fun _ h => by
    simp only [Bool.and_eq_true] at h
    exact not_oneSignedAttempt (by decide) h.1.1

theorem oneSignedAttempt_beyond_results : ctxSigns.Fails (Faults.only .showEachAccepted) fun σ =>
    σ.OneSignature → ctxSigns.OneSignedAttempt Faults.none σ :=
  fails_of_run goodR preFreeR each_run fun _ h hq => by
    simp only [Bool.and_eq_true] at h
    exact not_oneSignedAttempt (by decide) h.1.1 (hq (oneSignature_of_noResult h.1.2))

theorem attemptsInTurn_needs_first : ctxSigns.Fails (Faults.only .showEachAccepted) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_run goodR preFreeR each_run fun _ h => by
    simp only [Bool.and_eq_true] at h
    refine not_attemptsInTurn h.2 fun s η pub st r hq hT => ?_
    simp only [notFirst, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hq
    exact absurd (hT.2.2.2.2.2 hq.1.1).1 (by simp [hq.2])

end Wit

end Gyre.Async
