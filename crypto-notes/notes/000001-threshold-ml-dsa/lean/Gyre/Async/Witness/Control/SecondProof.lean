import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def flatProof (u : Z) (r : ℕ) : Proof ℕ Z := ⟨none, List.replicate 4 ([0, 0], r), [u, 0], []⟩

def twoSent (pa pb : Proof ℕ Z) : List Ac := [fromFour 0 (.proof (.pre 0) pa), fromFour 1 (.proof (.pre 0) pb)]

def splitHold (pa pb : Proof ℕ Z) : List (St → List Ac) :=
  upToTwo ++ sendAll ++
    [fun _ => twoSent pa pb ++ [ar 0 (.proofEcho late (.pre 0) 2 4), ar 1 (.proofEcho late (.pre 0) 2 4),
        fromFour 0 (.proofEcho (.pre 0) 2 4 pa), fromFour 1 (.proofEcho (.pre 0) 2 4 pb)],
      fun _ => [0, 1].flatMap fun a => [ar a (.proofHold late (.pre 0) 2 4), ar a (.endsShow late (.pre 0) 2 4)]]

theorem shortHold_run : playK ctx (Faults.only .proofHoldShort) (splitHold (flatProof 0 0) (flatProof 1 0)) State.init
    (fun σ => noLuckIn ctx σ && (twiceTest 4 σ && (seen σ 15 1).isSome)) = true := by
  decide +kernel

theorem pointsTrue_needs_proofQuorum : ctx.Fails (Faults.only .proofHoldShort) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree shortHold_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_proofQuorum : ctx.Fails (Faults.only .proofHoldShort) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree shortHold_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

theorem partHold_run : playK ctx (Faults.only .proofHoldPart) (splitHold (flatProof 0 0) (flatProof 0 1)) State.init
    (fun σ => noLuckIn ctx σ && (twiceTest 4 σ && (seen σ 15 1).isSome)) = true := by
  decide +kernel

theorem pointsTrue_needs_wholeProof : ctx.Fails (Faults.only .proofHoldPart) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree partHold_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_wholeProof : ctx.Fails (Faults.only .proofHoldPart) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree partHold_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

theorem unheldEnds_run : playK ctx (Faults.only .endsUnheld) (upToTwo ++ sendAll ++
    [fun _ => twoSent (flatProof 0 0) (flatProof 1 0) ++
      [ar 0 (.endsShow late (.pre 0) 2 4), ar 1 (.endsShow late (.pre 0) 2 4)]]) State.init
    (fun σ => noLuckIn ctx σ && (twiceTest 4 σ && (seen σ 15 1).isSome)) = true := by
  decide +kernel

theorem pointsTrue_needs_heldEnds : ctx.Fails (Faults.only .endsUnheld) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree unheldEnds_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_heldEnds : ctx.Fails (Faults.only .endsUnheld) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree unheldEnds_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

def endsUp (js : List ℕ) : List (St → List Ac) :=
  [fun _ => each fun a => js.map fun j => ar a (.proofEcho late (.pre 0) 2 j),
    fun _ => each fun a => js.flatMap fun j => [ar a (.proofHold late (.pre 0) 2 j), ar a (.endsShow late (.pre 0) 2 j)]]

theorem anyPosition_run : playK ctx (Faults.only .endsAnyPosition) (upToTwo ++ sendAll ++ endsUp [2]) State.init
    (fun σ => noLuckIn ctx σ && (offTest ctx (isFrame 15 1 4) σ && (seen σ 15 1).isSome)) = true := by
  decide +kernel

theorem pointsTrue_needs_proverPosition : ctx.Fails (Faults.only .endsAnyPosition) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree anyPosition_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_proverPosition : ctx.Fails (Faults.only .endsAnyPosition) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree anyPosition_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

def endsFalse (σ : St) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .ends s st run j e => decide (run = 2 ∧ st = .pre 0 ∧ s = late) && heldM ctx σ late fun ds =>
        proofsAll σ late (.pre 0) 2 j fun pf =>
          !decide (e = ctx.endsOn Faults.none late (onDeals ds) (.pre 0) 2 j pf (ctx.truePt late j))
    | _ => false

theorem not_decodedTrue_ends {σ : St} (h : endsFalse σ = true) : ¬ ctx.DecodedTrue Faults.none σ := by
  intro k
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
  obtain ⟨pub, pf, hp, hh, he⟩ := k.2.2 _ _ _ _ _ ⟨x, hx, hy⟩
  obtain ⟨e, k1, -⟩ := presc_mul preFree (hp.resolve_left fun k => absurd k.1 (by decide)).2 h
  have k2 := proofsAll_sound k1 hh
  rw [← e] at k2
  simp [← he] at k2

theorem atZero_run : playK ctx (Faults.only .endsAtZero) (upToTwo ++ sendAll ++ endsUp [2] ++
    [fun _ => [ar 0 (.endsDec late (.pre 0) 2 2 [1, 2, 3])]]) State.init
    (fun σ => noLuckIn ctx σ && endsFalse σ) = true := by
  decide +kernel

theorem decodedTrue_needs_place : ctx.Fails (Faults.only .endsAtZero) (ctx.DecodedTrue Faults.none) :=
  fails_of_run good preFree atZero_run fun _ => not_decodedTrue_ends

end Fallback

end Gyre.Async
