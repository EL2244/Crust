import Gyre.Async.Witness.Control.OutBase

namespace Gyre.Async

namespace Wit

def forkedFix : List (St → List Ac) :=
  keygenAcked ++
  [fun σ => each fun a => [.read a 0 (.fix keygenSid (acksOf σ keygenSid ++ [fourAcks (if a = 0 then 0 else 1)]))]] ++
  opening (fun _ => keygenSid) .coms ++ [fun _ => each fun a => [.loc a (.out (.endorse keygenSid))]]

def twoShown (σ : St) : Bool :=
  σ.sigs.any fun y => σ.sigs.any fun z => match y.x, z.x with
    | .out o, .out o' => decide (o.sid = o'.sid ∧ o.body.slots ≠ o'.body.slots)
    | _, _ => false

theorem oneOutput_needs_heldFix : ctx.Fails (Faults.only .noFixGate) State.OneOutput := by
  refine fails_of_run good preFree (ps := forkedFix) (t := twoShown) (by decide +kernel) fun σ k hO => ?_
  obtain ⟨y, hy, k⟩ := List.any_eq_true.1 k
  obtain ⟨z, hz, k⟩ := List.any_eq_true.1 k
  split at k
  · rename_i o o' e e'
    obtain ⟨h1, h2⟩ := of_decide_eq_true k
    exact h2 (by rw [hO y.p z.p o o' ⟨y, hy, rfl, e⟩ ⟨z, hz, rfl, e'⟩ h1])
  · cases k

end Wit

end Gyre.Async
