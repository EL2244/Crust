import Gyre.Async.Witness.Control.SecondMasked
import Gyre.Async.Witness.Control.SecondProof

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def withMasked (r : ℕ) : Proof ℕ Z := { flatProof 0 r with masked := [0, 0] }

def fromSplit (σ : St) (b r : ℕ) : Option (Z × Z) :=
  fromEnds σ 4 (shown σ 1 4 (dealsP σ) 4 (withMasked 0)) (shown σ b 4 (dealsP σ) 4 (withMasked r))

theorem key_needs_proofQuorum : ctxP.Fails (Faults.only .proofHoldShort) (ctxP.KeyHidden Faults.none) :=
  fails_of_run goodP preFreeP (ps := splitHold (withMasked 0) (withMasked 1))
    (t := fun σ => twiceTest 4 σ && isKey σ (fromSplit σ 2 1)) (by decide +kernel)
    fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

theorem key_needs_wholeProof : ctxP.Fails (Faults.only .proofHoldPart) (ctxP.KeyHidden Faults.none) :=
  fails_of_run goodP preFreeP (ps := splitHold (withMasked 0) (withMasked 1))
    (t := fun σ => twiceTest 4 σ && isKey σ (fromSplit σ 2 1)) (by decide +kernel)
    fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

theorem key_needs_heldEnds : ctxP.Fails (Faults.only .endsUnheld) (ctxP.KeyHidden Faults.none) :=
  fails_of_run goodP preFreeP (ps := upToTwo ++ sendAll ++ [fun _ => twoSent (withMasked 0) (withMasked 1) ++
      [ar 0 (.endsShow late (.pre 0) 2 4), ar 1 (.endsShow late (.pre 0) 2 4)]])
    (t := fun σ => twiceTest 4 σ && isKey σ (fromSplit σ 2 1)) (by decide +kernel)
    fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

end Fallback

end Gyre.Async
