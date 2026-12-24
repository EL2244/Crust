import Model.Party
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (coef toq ofInts)

section
variable (U : Setup) (s : World)
/-- An honest party wrote a share of the key k in the key generation n. Reported keys are among these. -/
def Born (n : Nat) (k : Key) : Prop := (∃ p, .wrote n p k ∈ s.log) ∧ ∃ r, s.runs[n]? = some r ∧ r.hd.kind = .keygen
/-- A message counts as signed once every honest signer of some online phase has begun that phase on it
(proofs/moulin-majority.md, section 1). Shares belong to one key if their public keys are equal (specs/moulin-majority-bytes.md, section 2). -/
def Signed (k : Key) (M : Bytes) : Prop :=
  ∃ n r k' cs I, s.runs[n]? = some r ∧ r.hd.kind = .batch ∧ r.hd.kh = some k' ∧ k'.pk = k.pk ∧
    ∀ i ∈ (U.par r.hd).hon (U.par r.hd).S, .begun n i cs I M ∈ s.log
/-- p holds a share of k under this name, and M' was approved for it with the set W: by its application, or, for the string of
its own key file, by p itself in the step that begins a phase on it. -/
def TookPart (k : Key) (M : Bytes) (name : Name) (W : Option (List (Fin 128))) (p : Party) : Prop :=
  ∃ d, s.disk p = some d ∧ d.key.pk = k.pk ∧ d.name = name ∧ .approved p ⟨name, M, W⟩ ∈ s.log
def Quorum (d : Nat) (L : List (Fin 128)) : Prop := L.Nodup ∧ L ⊆ (U.com d).parties ∧ (U.com d).T ≤ L.length
def Level1 (k : Key) (M : Bytes) : Prop :=
  ∃ d L, Quorum U d L ∧ ∀ i ∈ L, (U.com d).cor i = true ∨ ∃ name W, TookPart s k M name W (d, i)
def Level4 (k : Key) (M : Bytes) : Prop :=
  ∃ d W name, Quorum U d W ∧ ∀ i ∈ W, (U.com d).cor i = true ∨ TookPart s k M name (some W) (d, i)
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
  play U cap false A (fun E o s => .ret (decide ((∃ n, Born s n o.1) ∧ Short o.2 ∧ tOf (E.xa o.1.ρ) o.2 = o.1.t ∧ o.1.Hinted))) eng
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
