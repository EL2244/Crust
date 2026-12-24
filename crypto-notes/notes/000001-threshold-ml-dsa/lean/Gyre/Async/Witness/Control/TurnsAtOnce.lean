import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def untested (c : Ctx Z Z ℕ) (s : Sd) (η : Shape) (pub : Pub ℕ Z) (_ : Step) (r : ℕ) : Bool :=
  decide (0 < c.attemptSetNumber s η (valsAt pub.vals) r) &&
    (List.range r).any fun a => c.liveAttempt s η (valsAt pub.vals) a &&
      decide (c.attemptSetNumber s η (valsAt pub.vals) a = 0) &&
      (c.circ.reads s η (.psi a)).any fun u => decide (u ∉ pub.vals.map (·.1))

theorem atOnce_run : playDrop ctxSigns (Faults.only .attemptsAtOnce)
    (toSignE ++ attemptSetTests ssE [2, 3] ++ showsEight 3 ++ attemptSetTests ssE [0, 1] ++ showsEight 0) State.init
    (fun σ => noLuckIn ctxSigns σ && (twoSignedB ctxSigns σ 0 3 && turnB ctxSigns σ (untested ctxSigns))) = true := by
  rw [playDrop_each]; decide +kernel

theorem oneSignedAttempt_needs_turns : ctxSigns.Fails (Faults.only .attemptsAtOnce) (ctxSigns.OneSignedAttempt Faults.none) :=
  fails_of_drop goodR preFreeR atOnce_run (fun _ _ => rfl) fun _ h => not_oneSignedAttempt (by decide) (Bool.and_eq_true_iff.1 h).1

theorem attemptsInTurn_needs_turns : ctxSigns.Fails (Faults.only .attemptsAtOnce) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_drop goodR preFreeR atOnce_run (fun _ _ => rfl) fun _ h => by
    refine not_attemptsInTurn (Bool.and_eq_true_iff.1 h).2 fun s η pub st r hq hT => ?_
    simp only [untested, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hq
    obtain ⟨h0, a, -, ⟨hl, hw⟩, u, hu, hn⟩ := hq
    exact hn (((hT.2.2.2.1 0 h0).1 a hl hw).1 u hu)

end Wit

end Gyre.Async
