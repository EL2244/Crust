import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def unshown (c : Ctx Z Z ℕ) (s : Sd) (η : Shape) (pub : Pub ℕ Z) (_ : Step) (r : ℕ) : Bool :=
  decide (0 < c.attemptSetNumber s η (valsAt pub.vals) r) &&
    ((List.range r).any fun a => c.liveAttempt s η (valsAt pub.vals) a &&
      decide (c.attemptSetNumber s η (valsAt pub.vals) a = 0) && c.acceptedAttempt s η (valsAt pub.vals) a) &&
    pub.vals.all fun y => match y.1 with
      | .lam _ => false
      | _ => true

theorem unshown_run : playDrop ctxSigns (Faults.only .settleEarly)
    (toSignE ++ attemptSetTests ssE [0, 1] ++ showsEight 0 ++ attemptSetTests ssE [2, 3] ++ showsEight 3) State.init
    (fun σ => noLuckIn ctxSigns σ && (twoSignedB ctxSigns σ 0 3 && turnB ctxSigns σ (unshown ctxSigns))) = true := by
  rw [playDrop_each]; decide +kernel

theorem oneSignedAttempt_needs_stepEight : ctxSigns.Fails (Faults.only .settleEarly) (ctxSigns.OneSignedAttempt Faults.none) :=
  fails_of_drop goodR preFreeR unshown_run (fun _ _ => rfl) fun _ h => not_oneSignedAttempt (by decide) (Bool.and_eq_true_iff.1 h).1

theorem attemptsInTurn_needs_stepEight : ctxSigns.Fails (Faults.only .settleEarly) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_drop goodR preFreeR unshown_run (fun _ _ => rfl) fun _ h => by
    refine not_attemptsInTurn (Bool.and_eq_true_iff.1 h).2 fun s η pub st r hq hT => ?_
    simp only [unshown, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at hq
    obtain ⟨⟨h0, a, -, ⟨hl, hw⟩, ha⟩, hv⟩ := hq
    rcases (hT.2.2.2.1 0 h0).2 with e | ⟨b, -, -, -, hb⟩
    · exact absurd (e a hl hw) (by simp [ha])
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 hb
      simpa [e] using hv y hy

end Wit

end Gyre.Async
