import Gyre.Async.Witness.Control.SecondProof

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def pubTwo (σ : St) : Pub ℕ Z := onDeals [dealAt σ 1, dealAt σ 2]

def trueVec (σ : St) : List Z := ctx.mulVals Faults.none late (pubTwo σ) (.pre 0) 4 1 (ctx.truePt late 4)

def trueProof (σ : St) : Proof ℕ Z := ctx.proofOn Faults.none late (pubTwo σ) (.pre 0) 4 (ctx.truePt late 4) [1, 1, 1, 1]

def vecUp (σ : St) : List Z := [(trueVec σ).headD 0 + 1, (trueVec σ).getD 1 0]

def vecShift (σ : St) : List Z := [(trueVec σ).headD 0 + 1, (trueVec σ).getD 1 0 - 1]

def hashOn (v : List Z) (pf : Proof ℕ Z) : Proof ℕ Z := { pf with hashes := pf.hashes.set 0 (v, 1) }

def bump (pf : Proof ℕ Z) : Proof ℕ Z := { pf with ts := [pf.ts.headD 0 + 1, pf.ts.getD 1 0] }

def kingEnds (js : List ℕ) : List Ac := js.map fun j => ar 0 (.endsDec late (.pre 0) 2 j [1, 2, 3])

def attemptTake (pf : St → Proof ℕ Z) (v : St → List Z) : List (St → List Ac) :=
  upToTwo ++ sendAll ++
    [fun σ => (each fun a => [fromFour a (.proof (.pre 0) (pf σ))]) ++ [fromFour 0 (.mulVec (.pre 0) (v σ) 1)]] ++
    endsUp [1, 2, 4] ++ [fun _ => kingEnds [1, 2, 4] ++ [ar 0 (.mulKing late (.pre 0) [1, 2, 4] 1)]]

def tookFalse (σ : St) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .took s st j k _ _ xs => decide (st = .pre 0 ∧ s = late) && heldM ctx σ late fun ds =>
        !decide (xs = ctx.mulVals Faults.none late (onDeals ds) (.pre 0) j k (ctx.truePt late j))
    | _ => false

theorem not_takenTrue {σ : St} (h : tookFalse σ = true) : ¬ ctx.TakenTrue Faults.none σ := by
  intro k
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  obtain ⟨pub, hp, -, he⟩ := k.2 _ _ _ _ _ _ _ ⟨x, hx, hy⟩
  obtain ⟨e, k1, -⟩ := presc_mul preFree hp h
  rw [← e] at k1
  simp [← he] at k1

def takeTest (σ : St) : Bool := offTest ctx (isFrame 11 1 2) σ && tookFalse σ

theorem noSum_run : playK ctx (Faults.only .takeNoSum) (attemptTake (fun σ => hashOn (vecUp σ) (trueProof σ)) vecUp)
    State.init (fun σ => noLuckIn ctx σ && takeTest σ) = true := by
  decide +kernel

theorem pointsTrue_needs_sum : ctx.Fails (Faults.only .takeNoSum) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree noSum_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem takenTrue_needs_sum : ctx.Fails (Faults.only .takeNoSum) (ctx.TakenTrue Faults.none) :=
  fails_of_run good preFree noSum_run fun _ h => not_takenTrue (Bool.and_eq_true_iff.1 h).2

theorem noHash_run : playK ctx (Faults.only .takeNoHash) (attemptTake trueProof vecShift) State.init
    (fun σ => noLuckIn ctx σ && takeTest σ) = true := by
  decide +kernel

theorem pointsTrue_needs_hash : ctx.Fails (Faults.only .takeNoHash) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree noHash_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem takenTrue_needs_hash : ctx.Fails (Faults.only .takeNoHash) (ctx.TakenTrue Faults.none) :=
  fails_of_run good preFree noHash_run fun _ h => not_takenTrue (Bool.and_eq_true_iff.1 h).2

theorem noProduct_run : playK ctx (Faults.only .takeNoProduct)
    (attemptTake (fun σ => bump (hashOn (vecUp σ) (trueProof σ))) vecUp) State.init
    (fun σ => noLuckIn ctx σ && takeTest σ) = true := by
  decide +kernel

theorem pointsTrue_needs_product : ctx.Fails (Faults.only .takeNoProduct) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree noProduct_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem takenTrue_needs_product : ctx.Fails (Faults.only .takeNoProduct) (ctx.TakenTrue Faults.none) :=
  fails_of_run good preFree noProduct_run fun _ h => not_takenTrue (Bool.and_eq_true_iff.1 h).2

end Fallback

end Gyre.Async
