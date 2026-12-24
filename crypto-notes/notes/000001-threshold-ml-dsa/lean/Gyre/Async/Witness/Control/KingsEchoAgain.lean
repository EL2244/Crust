import Gyre.Async.Witness.Control.KingsTwoUses

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def secondSums : List (St → List Ac) :=
  unprovedH ++ summingH ++
    [fun _ => each fun a => [fromOne a (.sums (.pre 0) [0, 0]), kg a .digestEcho],
      fun σ => (each fun a => ((σ.procs[a]?).bind (·.echoedDigest sid (.pre 0))).toList.map fun dg =>
        fromOne a (.digest dg)) ++ [1, 2].flatMap fun a => [kg a .digestHold, kg a .check],
      fun _ => [0, 1].map fun a => fromOne a (.sums (.pre 0) [1, 0])]

def echoAgain : List (St → List Ac) :=
  [fun _ => [kg 0 .digestEcho, kg 1 .digestEcho],
    fun σ => ((σ.procs[0]?).bind (·.echoedDigest sid (.pre 0))).toList.map (fun dg => fromOne 0 (.digest dg)) ++
      [kg 0 .digestHold, kg 0 .check]]

def echoPairK : Faults := fun g => Faults.only .digestEchoAgain g || Faults.only .keepLast g

def twoHeld (σ : St) : Bool :=
  ((σ.procs[0]?).bind (·.heldDigest sid (.pre 0))).any fun dg =>
    ((σ.procs[1]?).bind (·.heldDigest sid (.pre 0))).any fun dg' => decide (dg ≠ dg')

theorem held_mem {x : Proc ℕ Z} {dg : Digest ℕ Z} (h : x.heldDigest sid (.pre 0) = some dg) :
    .digestHeld dg ∈ x.mem ∧ dg.sid = sid ∧ dg.st = .pre 0 := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp at e
  obtain ⟨e1, rfl⟩ := e
  exact ⟨hy, e1⟩

theorem not_oneDigest_of_twoHeld {σ : St} (h : twoHeld σ = true) : ¬ σ.OneDigest := fun k => by
  obtain ⟨dg, e, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨dg', e', h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨x, hx, hd⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨x', hx', hd'⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨m, e1, e2⟩ := held_mem hd
  obtain ⟨m', e1', e2'⟩ := held_mem hd'
  exact of_decide_eq_true h (k.1 _ _ ⟨x, List.mem_of_getElem? hx, m⟩ ⟨x', List.mem_of_getElem? hx', m'⟩
    (e1.trans e1'.symm) (e2.trans e2'.symm))

theorem oneDigest_needs_oneEcho : ctxH.Fails echoPairK State.OneDigest ∧
    ctxH.Fails echoPairK (ctxH.PairsHidden Faults.none) := by
  have h : playK ctxH echoPairK (secondSums ++ echoAgain) State.init (fun σ => noLuckIn ctxH σ &&
      (twoHeld σ && (twoDigests σ && readsTwoDigests σ))) = true := by
    decide +kernel
  refine ⟨fails_of_run goodH preFreeH h fun σ k => ?_, fails_of_run goodH preFreeH h fun σ k => ?_⟩ <;>
    simp only [Bool.and_eq_true] at k
  · exact not_oneDigest_of_twoHeld k.1
  · exact not_hidden_two rfl σ k.2.1

end Kings

end Control

end Gyre.Async
