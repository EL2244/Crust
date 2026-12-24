import Gyre.Async.Witness.Control.SecondTake

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

theorem unheldTwo_run : playK ctx (Faults.only .noDealGate)
    (upToOne ++ fallAll ++ dealtUp 2 ++ [fun σ => reading (dealEntry σ 2)] ++ sendAll) State.init
    (fun σ => noLuckIn ctx σ && offTest ctx (isFrame 12 1 4) σ) = true := by
  decide +kernel

theorem pointsTrue_needs_heldTwo : ctx.Fails (Faults.only .noDealGate) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree unheldTwo_run fun _ h => (off_fails preFree h).1

def seenToward (σ : St) (a k : ℕ) : Option Z :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, a', _, k', _, .mulVec _ xs _⟩ => if y.x.1 = 3 ∧ a' = a ∧ k' = k ∧ s = late then xs.head? else none
    | _ => none

theorem offForm_of_seen {σ : St} (h : (seenToward σ 1 2).isSome = true) : ctx.OffForm Faults.none σ late := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨pid, p, q, m⟩, hy, e⟩ := List.exists_of_findSome?_eq_some hv
  dsimp only at e
  split at e
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ := Option.ite_none_right_eq_some.1 e
    exact Or.inl ⟨3, _, ⟨_, hy, rfl⟩, rfl, fun k => absurd (k.2 trivial) (by decide : ¬ late.party 2 = some 3)⟩
  · cases e

def fromTwoKings (σ : St) (j : ℕ) : Z :=
  let k := j % 3 + 1
  nodes.inv (4 - k) * (4 * (seenToward σ j k).getD 0 - k * (seenToward σ j 4).getD 0)

theorem anyParty_run : playK ctx (Faults.only .sendAnyParty) (upToTwo ++ sendAll) State.init (fun σ =>
    noLuckIn ctx σ && ((seenToward σ 1 2).isSome && readsTop ctx σ (fromTwoKings σ))) = true := by
  decide +kernel

theorem pointsTrue_needs_kingAlone : ctx.Fails (Faults.only .sendAnyParty) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree anyParty_run fun _ h =>
    not_pointsTrue (.inl (offForm_of_seen (Bool.and_eq_true_iff.1 h).1))

def kingTwo (σ : St) (a k : ℕ) : Z :=
  (((σ.procs[a]?).bind fun x => x.vecOf late k (11, some (.pre 0), 2, 0)).getD []).headD 0

def lineAt (σ : St) (a k : ℕ) : List Z :=
  [kingTwo σ a k - k * (kingTwo σ a (k + 1) - kingTwo σ a k), kingTwo σ a (k + 1) - kingTwo σ a k]

def splitTake : List (St → List Ac) :=
  upToTwo ++ sendAll ++
    [fun σ => (each fun a => [fromFour a (.proof (.pre 0) (hashOn (vecUp σ) (trueProof σ)))]) ++
      [fromFour 0 (.mulVec (.pre 0) (vecUp σ) 1)]] ++
    endsUp [1, 2, 3, 4] ++
    [fun _ => kingEnds [1, 2, 4] ++ [ar 0 (.mulKing late (.pre 0) [1, 2, 4] 1)] ++ [1, 2].flatMap fun a =>
        ([1, 2, 3].map fun j => ar a (.endsDec late (.pre 0) 2 j [1, 2, 3])) ++
          [ar a (.mulKing late (.pre 0) [1, 2, 3] 1)],
      fun σ => [fromFour 0 (.fromKing (.pre 0) 2 [evalCol (lineAt σ 0 1) 4]),
        ar 0 (.mulTake late (.pre 0) [1, 2, 4] [lineAt σ 0 1]),
        fromFour 1 (.fromKing (.pre 0) 2 [evalCol (lineAt σ 1 2) 4]),
        ar 1 (.mulTake late (.pre 0) [2, 3, 4] [lineAt σ 1 2])]]

theorem splitTake_run : playK ctx (Faults.only .takeNoSum) splitTake State.init
    (fun σ => noLuckIn ctx σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_sum : ctx.Fails (Faults.only .takeNoSum) State.OneOutcome :=
  fails_of_run good preFree splitTake_run fun _ => not_oneOutcome

end Fallback

end Gyre.Async
