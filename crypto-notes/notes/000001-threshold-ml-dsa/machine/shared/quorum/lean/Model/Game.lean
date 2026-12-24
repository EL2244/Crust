import Model.Party
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (coef toq ofInts)

section
variable (s : World)
/-- An honest party wrote a share of the key k in the key generation n. Reported keys are among these. -/
def Born (n : Nat) (k : Key) : Prop := (∃ p, .wrote n p k ∈ s.log) ∧ ∃ r, s.runs[n]? = some r ∧ r.hd.kind = .keygen
/-- A message counts as signed once a share of the late coin of a phase on it has left. Shares belong to one key if their public keys are
equal. -/
def Signed (_ : Setup) (s : World) (k : Key) (M : Bytes) : Prop :=
  ∃ n r k' j I v, s.runs[n]? = some r ∧ r.hd.kind = .batch ∧ r.hd.kh = some k' ∧ k'.pk = k.pk ∧ s.Said n j (.psi I M) v
end

abbrev Adv (α : Type) := Env → Prog Cmd Ans α
def askBit (q : VQ) : Prog VQ VA Bool := .ask q fun a => match a with | .bit b => .ret b | _ => Prog.fail
noncomputable def play (U : Setup) (cap : Caps) (named : Bool) {α : Type} (A : Adv α) (fin : Env → α → World → Prog VQ VA Bool)
    (S : Sys EngQ RunOut) : Rat :=
  envLaw.E fun E => ((((A E).via (ctrl U cap E named) {}).bind fun r => fin E r.1 r.2).out (vaultSys E S cap.run)).Pr id

/-- A valid signature under a key that honest parties made, on a message that exc does not excuse. -/
noncomputable def forged (exc : World → Key → Bytes → Prop) (o : Key × Bytes × Bytes) (s : World) : Prog VQ VA Bool :=
  match (List.range s.runs.length).find? fun n => Born s n o.1 with
  | some n => if exc s o.1 o.2.1 then .ret false else askBit (.forge n o.1 o.2.1 o.2.2)
  | none => .ret false
noncomputable def succUF (U : Setup) (cap : Caps) (named : Bool) (exc : World → Key → Bytes → Prop)
    (A : Adv (Key × Bytes × Bytes)) : Rat := play U cap named A (fun _ => forged exc) eng

/-- The key generation at the root of a name. -/
def Name.root : Name → Option Rid
  | .nil => none
  | .at hd old ns _ => if hd.kind = .keygen then some ⟨hd, old, ns⟩ else old.root
noncomputable def succKey (U : Setup) (cap : Caps) (A : Adv (Key × (Nat → Int))) : Rat :=
  play U cap false A (fun E o s => .ret (decide ((∃ n, Born s n o.1) ∧ Short o.2 ∧ tOf (E.xa o.1.ρ) o.2 = o.1.t))) eng
/-- … or the stored share of an honest party (only honest parties have a disk here). -/
noncomputable def guessed (o : Party × Vec) (s : World) : Prog VQ VA Bool :=
  match ((s.disk o.1).bind (·.name.root)).bind s.runs.idxOf? with
  | some n => askBit (.guess n o.1 ⟨o.2, ⟨0, []⟩, 0, []⟩)
  | none => .ret false
noncomputable def succShare (U : Setup) (cap : Caps) (A : Adv (Party × Vec)) : Rat :=
  play U cap false A (fun _ => guessed) eng

/-- Calls of H, and all other commands. -/
def Cmd.isHash : Cmd → Nat | .hash _ => 1 | _ => 0
def Cmd.isMsg : Cmd → Nat | .hash _ => 0 | _ => 1

end E2E
