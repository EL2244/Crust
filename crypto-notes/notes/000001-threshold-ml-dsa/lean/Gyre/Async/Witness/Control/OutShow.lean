import Gyre.Async.Witness.Control.OutBase

namespace Gyre.Async

namespace Wit

def forgedAck : List (St → List Ac) :=
  keygenAcked ++ deciding (fun _ => keygenSid) .fix
    (fun σ => .fix keygenSid ((1, 0, [(0, 0), (0, 0), (0, 0)]) :: (acksOf σ keygenSid).drop 1)) ++
  opening (fun _ => keygenSid) .coms ++ showing (fun _ => keygenSid) committee1

def misread (σ : St) : Bool :=
  (madeOut σ keygenSid).any fun o => outHeld σ o && decide (o.sid = keygenSid ∧ o.body.committee = committee1) &&
    (ctx.readShare 0 o 1).any fun y => !ctx.sharePass Faults.none o 1 y

theorem outputsTrue_needs_ackSignature : ctx.Fails (Faults.only .fixUnsigned) (ctx.OutputsTrue Faults.none) := by
  refine fails_of_run good preFree (ps := forgedAck) (t := misread) (by decide +kernel) fun σ k hT => ?_
  simp only [misread, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.not_eq_true'] at k
  obtain ⟨o, -, ⟨h1, h2, h3⟩, y, hy, h4⟩ := k
  obtain ⟨-, -, ys, -, -, sh, hS, hr⟩ := hT bitsOk _ (outHeld_sound h1)
  have e := hr 1 0 (by rw [h3]; rfl) rfl
  rw [hy, Option.some.injEq] at e
  rw [e, hS.2 1 (by rw [h2]; decide)] at h4
  cases h4

end Wit

end Gyre.Async
