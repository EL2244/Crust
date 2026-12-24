import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def ctxMsg : Ctx Z Z ℕ :=
  { ctxE false plan0 with circ := { circE false plan0 with
      forms := fun s η _ vals st => (circE false plan0).forms s η none vals st
      result := fun _ _ m vals r => (valsAt vals (.lam r)).head?.map (· + (m : Z)) } }

theorem goodMsg : ctxMsg.Good :=
  { (goodE : (ctxE false plan0).Good) with
    attemptOnly := fun s η _ => (goodE (stop := false) (p := plan0)).attemptOnly s η none }

def twoSignaturesB (σ : St) : Bool :=
  usedB σ fun s st pub => decide (st = .lam 0 ∧ pub.msgs.length = 1) &&
    (ctxMsg.trueSignature Faults.none s pub 0).any fun sg => usedB σ fun s' st' pub' =>
      decide (st' = .lam 0 ∧ pub'.msgs.length = 1) && decide (s' = s) &&
        (ctxMsg.trueSignature Faults.none s' pub' 0).any fun sg' => decide (sg ≠ sg')

theorem oneSignedAttempt_needs_held : ctxMsg.Fails (Faults.only .noMsgGate) (ctxMsg.OneSignedAttempt Faults.none) :=
  fails_of_run goodMsg (preFreeE (stop := false) (p := plan0))
    (ps := keygenPhasesE ++ resharePhasesE ++ signStartE.take 5 ++
      [fun σ => [.read 0 0 (.msg (ssE σ) 1 5), .read 1 0 (.msg (ssE σ) 1 6), .read 2 0 (.msg (ssE σ) 1 6)]] ++
      attemptSetTests ssE [0] ++ [fun σ => [ar 0 (.showPts (ssE σ) (.lam 0)), ar 1 (.showPts (ssE σ) (.lam 0))]])
    (t := twoSignaturesB) (by decide +kernel) fun _ h hO => by
      obtain ⟨s, st, run, pub, hu, h⟩ := usedB_sound h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
      obtain ⟨⟨rfl, hl⟩, sg, hs, h⟩ := h
      obtain ⟨s', st', run', pub', hu', h⟩ := usedB_sound h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
      obtain ⟨⟨⟨rfl, hl'⟩, rfl⟩, sg', hs', hne⟩ := h
      exact hne (hO _ _ _ _ _ _ _ _ _ hu hu' (hl.trans hl'.symm) hs hs').2

end Wit

end Gyre.Async
