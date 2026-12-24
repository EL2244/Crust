import Gyre.Async.Witness.Control.KingsParts

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def twoEnds (σ : St) : Bool :=
  joinedB σ sid && (σ.procs[0]?).any fun x => (σ.procs[1]?).any fun y =>
    x.mem.any fun z => y.mem.any fun z' => match z, z' with
      | .endsOn s st run j pf, .endsOn s' st' run' j' pf' =>
        decide (s = sid ∧ s' = sid ∧ st = st' ∧ run = run' ∧ j = j' ∧ pf ≠ pf')
      | _, _ => false

theorem not_hidden_ends {c : Ctx Z Z ℕ} (h2 : c.honest sid 2 = true) (σ : St) (h : twoEnds σ = true) :
    ¬ c.PairsHidden Faults.none σ := fun k => by
  rw [twoEnds, Bool.and_eq_true] at h
  have hj := joinedB_sound h.1
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h.2
  obtain ⟨y, hy, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨z, hz, h⟩ := List.any_eq_true.1 h
  obtain ⟨z', hz', h⟩ := List.any_eq_true.1 h
  cases z <;> cases z' <;> simp only [Bool.false_eq_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hne⟩ := of_decide_eq_true h
  exact ((k sid hj).1 2 h2).1 (.sptTwo (Or.inr (Or.inl
    ⟨_, _, _, _, _, Or.inr ⟨x, List.mem_of_getElem? hx, hz⟩, Or.inr ⟨y, List.mem_of_getElem? hy, hz'⟩, hne⟩)))

theorem pairsHidden_needs_heldDigest : ctx.Fails (Faults.only .checkUnheld) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := unproved ++ [echoing fun a => a, fun _ => [kg 0 .check, kg 1 .check]])
    (t := twoDigests) (by decide +kernel) (not_hidden_two rfl)

theorem pairsHidden_needs_echoHash : ctx.Fails (Faults.only .digestAnyEcho) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := unproved ++ [echoing fun a => a, checking]) (t := twoDigests) (by decide +kernel)
    (not_hidden_two rfl)

def shortHold : St → List Ac := fun σ => [0, 1].flatMap fun a =>
  (((σ.procs[a]?).bind (·.echoedDigest sid (.pre 0))).toList.map fun dg => fromOne a (.digest dg)) ++
    [kg a .digestHold, kg a .check]

theorem pairsHidden_needs_digestCount : ctx.Fails (Faults.only .digestHoldShort) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := unproved ++ [echoing fun a => a, shortHold]) (t := twoDigests) (by decide +kernel)
    (not_hidden_two rfl)

def readsCheck (σ : St) : Bool :=
  onDeals σ fun D => (checkFrom σ 2).any fun u => decide (u = pointOf D 2)

theorem pairsHidden_needs_nu : ctx.Fails (Faults.only .checkNoNu) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := nuRun) (t := fun σ => sentOff ctx σ && (dealHeld σ && readsCheck σ))
    (by decide +kernel) fun σ h => not_hidden_off preFree rfl σ (Bool.and_eq_true_iff.1 h).1

theorem pairsHidden_needs_proved : ctx.Fails (Faults.only .proofInAnyStep) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := unproved ++ [echoing fun _ => 7, checking,
      fun _ => each fun a => [ar a (.proofEcho sid (.pre 0) 1 2)],
      fun _ => [ar 0 (.proofHold sid (.pre 0) 1 2), ar 0 (.endsShow sid (.pre 0) 1 2)]])
    (t := sentOff ctx) (by decide +kernel) (not_hidden_off preFree rfl)

def falseCheck (σ : St) (u : Z) : Proof ℕ Z := ⟨(checkAt σ 0).bind (·.dg), [], [u], []⟩

theorem pairsHidden_needs_proofCount : ctx.Fails (Faults.only .proofHoldShort) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := proved ++ [echoing fun _ => 7, checking,
      fun σ => each fun a => [fromOne a (.check (.pre 0) (falseCheck σ (if a = 0 then 1 else 2))),
        ar a (.proofEcho sid (.pre 0) 1 1), fromOne a (.proofEcho (.pre 0) 1 1 (falseCheck σ (if a = 0 then 1 else 2)))],
      fun _ => [0, 1].flatMap fun a => [ar a (.proofHold sid (.pre 0) 1 1), ar a (.endsShow sid (.pre 0) 1 1)]])
    (t := twoEnds) (by decide +kernel) (not_hidden_ends rfl)

end Kings

end Control

end Gyre.Async
