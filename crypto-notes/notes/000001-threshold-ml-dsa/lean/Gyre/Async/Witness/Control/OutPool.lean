import Gyre.Async.Witness.Control.OutHold

namespace Gyre.Async

namespace Wit

def committeeFive : Committee ℕ := ⟨[0, 1, 5, 2], 1, 3⟩

theorem cards_need_oneCommittee : ctxOdd.Fails (Faults.only .holdOutPooled) ctxOdd.HeldShown ∧
    ctxOdd.Fails (Faults.only .holdOutPooled) (ctxOdd.OutputsTrue Faults.none) ∧
    ctxOdd.Fails (Faults.only .holdOutPooled) ctxOdd.OneKey :=
  fails_of_forged goodE preFreeE bitsOkE (ps := holdForged [committee1, committeeFive] committee1 [3, 4]) (by decide +kernel)

end Wit

end Gyre.Async
