import Gyre.Async.Witness.Control.SecondMasked
import Gyre.Async.Witness.Control.SecondProof

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def fromPosition (σ : St) (i : ℕ) : Option (Z × Z) :=
  fromEnds σ 1 ((proofsFrom σ 1).head?.bind (shown σ 1 1 (dealsP σ) 1))
    ((proofsFrom σ 2).head?.bind (shown σ 1 2 (dealsP σ) i))

theorem key_needs_proverPosition : ctxP.Fails (Faults.only .endsAnyPosition) (ctxP.KeyHidden Faults.none) :=
  fails_of_run goodP preFreeP (ps := upToTwo ++ sendAll ++ endsUp [1, 2])
    (t := fun σ => offTest ctxP (isFrame 15 1 4) σ && isKey σ (fromPosition σ 1)) (by decide +kernel)
    fun _ h => (off_fails preFreeP (Bool.and_eq_true_iff.1 h).1).2

def otherStmts (σ : St) : Stmts ℕ Z := stmtsAt σ late 2 [1, 2, 3] ++ [(4, { fourSays σ 2 with count := 2 })]

def otherTwo (σ : St) : Entry ℕ Z := .deal late 2 (otherStmts σ)

def twoDeals : List (St → List Ac) :=
  upToOne ++ fallAll ++ dealtUp 2 ++
    [fun σ => [.read 0 0 (dealEntry σ 2), .read 1 0 (otherTwo σ), .read 2 0 (dealEntry σ 2)]]

def fromDeals (σ : St) (b : ℕ) (D : Stmts ℕ Z) : Option (Z × Z) :=
  fromEnds σ 3 ((proofsFrom σ 3).head?.bind (shown σ 1 3 (dealsP σ) 3))
    ((proofsFrom σ 3).head?.bind (shown σ b 3 [dealAt σ 1, D] 3))

theorem key_needs_heldTwo : ctxP.Fails (Faults.only .noDealGate) (ctxP.KeyHidden Faults.none) :=
  fails_of_run goodP preFreeP (ps := twoDeals ++ sendAll ++ endsUp [3])
    (t := fun σ => offTest ctxP (isFrame 12 1 4) σ && isKey σ (fromDeals σ 2 (otherStmts σ))) (by decide +kernel)
    fun _ h => (off_fails preFreeP (Bool.and_eq_true_iff.1 h).1).2

end Fallback

end Gyre.Async
