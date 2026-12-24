import Model.SKC.Event
/-! The guess of a share of a reported sharing. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel E2E.RO

def AllHold (U : Setup) (s : World) (c : Nat) (d : Disk) : Prop :=
  ∀ i ∈ U.good c, ∃ d', s.disk (atId c i) = some d' ∧ d'.name = d.name ∧ d'.key = d.key
/-- The question to the vault, once all honest parties hold the sharing. -/
noncomputable def guessedC (U : Setup) (o : Party × Vec) (s : World) : Prog VQ VA Bool :=
  match s.disk o.1 with
  | some d => (match d.name.root.bind s.runs.idxOf? with
    | some n => if AllHold U s o.1.1 d then
        askBit (.guess n o.1 ⟨o.2, d.key, (U.com o.1.1).f, U.good o.1.1⟩) else .ret false
    | none => .ret false)
  | none => .ret false
variable {K : Kem1}
/-- The adversary names a stored share of a sharing that a party of the committee has reported. -/
def Found (o : (Party × Nat) × Vec) (s : RWorld K) : Prop :=
  ∃ d, (s.disk o.1.1)[o.1.2]? = some d ∧ Hit2 d.share o.2 ∧ ∃ i, ((o.1.1.1, i), d.name) ∈ s.marks
noncomputable def rfound (_ : Env) (o : (Party × Nat) × Vec) (s : RWorld K) : BP K Bool := .ret (decide (Found o s))
noncomputable def rfoundC (U : Setup) (E : Env) (o : (Party × Nat) × Vec) (s : RWorld K) : BP K Bool :=
  .ret (decide (Found o s ∧ SKC.RConsistent U E s ∧ SKC.AllStored U s))
end E2E
