import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def servedAgain (c : Ctx Z Z ℕ) (s : Sd) (η : Shape) (pub : Pub ℕ Z) (_ : Step) (r : ℕ) : Bool :=
  decide (c.attemptSetNumber s η (valsAt pub.vals) r = 1 ∧ pub.msgs.length = 1) &&
    (msgAt pub.msgs 1).any fun m => c.attemptSetSigned s η (valsAt pub.vals) m 0

theorem newest_run : playDrop ctxSigns (Faults.only .serveNewest)
    (toSignE ++ attemptSetTests ssE [0, 1] ++ signing ssE 0 ++ attemptSetTests ssE [2, 3] ++ showsEight 3) State.init
    (fun σ => noLuckIn ctxSigns σ && (twoSignedB ctxSigns σ 0 3 && turnB ctxSigns σ (servedAgain ctxSigns))) = true := by
  rw [playDrop_each]; decide +kernel

theorem oneSignedAttempt_needs_count : ctxSigns.Fails (Faults.only .serveNewest) (ctxSigns.OneSignedAttempt Faults.none) :=
  fails_of_drop goodR preFreeR newest_run (fun _ _ => rfl) fun _ h => not_oneSignedAttempt (by decide) (Bool.and_eq_true_iff.1 h).1

theorem attemptsInTurn_needs_count : ctxSigns.Fails (Faults.only .serveNewest) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_drop goodR preFreeR newest_run (fun _ _ => rfl) fun _ h => by
    refine not_attemptsInTurn (Bool.and_eq_true_iff.1 h).2 fun s η pub st r hq hT => ?_
    simp only [servedAgain, Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨index, h1, hi⟩ := hT.2.2.1
    rw [hq.1.1] at h1 hi
    have e0 : index 0 = 1 := hi 0 (by omega)
    have e1 := hi 1 (le_refl _)
    simp only [List.range_one, List.countP_singleton, e0, hq.2, if_true] at e1
    omega

end Wit

end Gyre.Async
