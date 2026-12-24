import Gyre.Async.Witness.Control.OutBase
import Gyre.Async.Witness.Model.Chain

namespace Gyre.Async

namespace Wit

theorem keygen_notKept : keygenCheck (Faults.only .keyNotKept) (fun _ => true) = true := by decide +kernel

theorem reshare_notKept : reshareCheck (Faults.only .keyNotKept) (fun _ => true) = true := by decide +kernel

theorem move_notKept : afterReshare (Faults.only .keyNotKept) movePhases
    (fun τ => (madeOut τ moveSid).any (twoKeys τ keyedOut)) = true := by decide +kernel

theorem oneKey_needs_kept : ctx.Fails (Faults.only .keyNotKept) ctx.OneKey := by
  refine fails_of_stage good preFree (reshareStage keygen_notKept reshare_notKept) move_notKept fun σ τ _ k hI => ?_
  obtain ⟨o, -, h⟩ := (Option.any_eq_true _ _).1 k
  exact not_oneKey (fun _ => had_graft_right hI) h

end Wit

end Gyre.Async
