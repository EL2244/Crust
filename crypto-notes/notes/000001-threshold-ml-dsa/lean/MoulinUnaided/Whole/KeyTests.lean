import MoulinUnaided.Proof.Box.Stored
/-! # Consistency of keys on committees with at least T honest parties

This module defines the final steps `brokenAt` and `unfitAt`. They read the key from the shares of the honest parties,
and they do so only for stored shares whose committee has at least T honest parties. The steps `broken` and `unfit`
ask for a fitting key on any committee, including one with fewer than T honest parties, where a solver cannot find the
key. The proposition `Inside` states that, for each oracle table and state under `G.Ok`, the chance that `brokenAt` or
`unfitAt` returns true is at most the chance that `broken` or `unfit` returns true. This module states this proposition and does not prove it. -/
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The committee of the stored share `key` has at least the threshold T of honest parties, that is, parties of `G.on
key.home` outside the corrupted set `G.C`. -/
def Many (G : Setup) (key : StoredShare) : Prop := G.t key.home ≤ #(G.on key.home \ G.C)
/-- The key that the shares of the honest parties give at 0 in state `s`. It combines the shares of `key` at the honest
parties `H` with the weights `weight Fp H` over the field Fp. It takes the secret component and maps each coefficient
to its representative of least absolute value. -/
def State.keyAt (s : State G) (key : StoredShare) : Pair := let H := G.on key.home \ G.C
  let x := (∑ j ∈ H, weight Moulin.Fp H j • s.sh key j).v.s; (fun i => (x.1 i).valMinAbs, fun i => (x.2 i).valMinAbs)
/-- Two entries of `l` carry stored shares with the same `of` field that both come from runs in `s.fair` and from
committees with at least T honest parties. These two shares give different keys under `keyAt`. -/
def State.Apart (s : State G) (l : List (StoredShare × Mat)) : Prop := ∃ x ∈ l, ∃ y ∈ l, x.1.of = y.1.of ∧ x.1.run ∈ s.fair ∧
  y.1.run ∈ s.fair ∧ Many G x.1 ∧ Many G y.1 ∧ s.keyAt x.1 ≠ s.keyAt y.1
/-- The final step pairs each reported stored share with the answer of the oracle `Ora.a` at its `rho`. It returns true if
a reported share of a run in `s.fair` is missing from `s.stored` at some honest party of its committee. It also returns
true if such a share, on a committee with at least T honest parties, fails `s.Whole` for the key that `keyAt` gives,
or if `Apart` holds for the list. -/
def brokenAt (_ : Unit) (s : State G) : X Bool := do
  let l ← s.reports.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide ((∃ x ∈ l, x.1.run ∈ s.fair ∧ ((∃ j ∈ G.on x.1.home \ G.C, (j, x.1) ∉ s.stored) ∨
    Many G x.1 ∧ ¬ s.Whole x.2 x.1 (s.keyAt x.1))) ∨ s.Apart l))
/-- The final step pairs each stored share in `s.stored` with the answer of the oracle `Ora.a` at its `rho`. It returns true
if two entries with the same `of` field differ in `rho` or `T`. It also returns true if a share of a run in `s.fair`,
on a committee with at least T honest parties, fails `s.Fit` for the key that `keyAt` gives, or if `Apart` holds for
the list. -/
def unfitAt (_ : Unit) (s : State G) : X Bool := do
  let l ← s.stored.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide ((∃ x ∈ l, ∃ y ∈ l, x.1.of = y.1.of ∧ (x.1.rho, x.1.T) ≠ (y.1.rho, y.1.T)) ∨
    (∃ x ∈ l, x.1.run ∈ s.fair ∧ Many G x.1 ∧ ¬ s.Fit x.2 x.1 (s.keyAt x.1)) ∨ s.Apart l))
def Inside : Prop := ∀ (G : Setup) O (s : State G), G.Ok →
  fixed O (brokenAt () s) true ≤ fixed O (broken () s) true ∧ fixed O (unfitAt () s) true ≤ fixed O (unfit () s) true
end MoulinUnaided.Box
