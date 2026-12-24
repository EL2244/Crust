import SeedEngine.Keyed.Statement.Keys
import SeedEngine.Statement.Honest

/-! # The engine on seeds: each read of a stream as a call

In `Statement.Real` the honest parties read one table. Here each read is a call that names the reader, its program and the label. A
party asks only for labels of keys that it has, builds a table from the answers, and runs the code of `Statement.Real` on it. The
two tables in the state serve nothing here but the mark that known streams are named.

A step asks for more than it needs: all its seeds under the name, MACs and pads with all other holders, covers under all its keys for
them, and at Verdict the pads toward all holders. This only raises the counts. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen]

variable (G) in
/-- Calls of the hash, and reads of a label by a holder that runs a program. -/
abbrev Ask := G.Hash ⊕ G.H × G.Program × G.Use
variable (G) in
/-- The answers. -/
abbrev Ask.Ans : G.Ask → Type := Two (Hash.Ans G) fun y => Use.Ans G y.2.2
variable (G) in
/-- Programs that call the hash and read streams. -/
abbrev Asking := Prog G.Ask (Ask.Ans G)

/-- A program that calls the hash only. -/
def hashOnly {α : Type} (p : Prog G.Hash (Hash.Ans G) α) : G.Asking α := p.via fun z => call (R := Ask.Ans G) (.inl z)

/-- Holder `j` asks for each label of a list. All other labels get a fixed value. -/
def collect (j : G.H) (P : G.Program) : List G.Use → G.Asking G.Answers
  | [] => pure (Classical.arbitrary _)
  | u :: l => do
    let a : Use.Ans G u ← call (R := Ask.Ans G) (.inr (j, P, u))
    (update · u a) <$> collect j P l

/-- Holder `j` asks once for each label that meets `p` and names a key that it has. Each `p` below fixes the name or digest, so these labels
are few (`StepReads`). -/
def reading (j : G.H) (P : G.Program) (p : G.Use → Prop) : G.Asking G.Table :=
  Answers.table <$> collect j P (univ.filter fun u => Has j u.key ∧ p u).toList

/-- The labels of the round after the view of a run, or of Verdict after the last round. -/
def Live.Wants (L : G.Live) : G.Use → Prop
  | .seed n _ => n = L.view.rid
  | .pad r g _ | .cover r g _ => L.view.len < L.req.prog.last ∧ r = (L.view.len + 1 : ℕ) ∧ g = L.view.now
  | .verdict g .. => L.req.prog.last ≤ L.view.len ∧ g = L.view.now
  | .join .. => False

/-- The state in which hidden and known streams are the table `t`. -/
def Real.on (s : G.Real) (t : G.Table) : G.Real := { s with hid := t, known := s.known.map fun _ _ => t }

/-- **The honest parties in query form.** A start reads its MACs after the name is formed, and puts them in place of those from the
state. A reply reads its pads after the new digest. The other steps read first. -/
def asks (X : G.Profile) : (c : G.Call) → G.Real → G.Asking (Call.Ans G c × G.Real)
  | .start i x priv, s => do
    let o ← hashOnly (engine X (.start i x priv) s)
    match o.1, X.parse x with
    | some (rid, _), some y => do
      let t ← reading i y.prog fun u => ∃ v, u = .join rid i v
      pure (some (rid, fun v => if v ∈ y.prog.targets ∧ v ≠ i then t.join rid i v else 0), o.2)
    | _, _ => pure o
  | .join i n y entry, s =>
    match s.runs i n with
    | .joining L => do
      let t ← reading i L.req.prog fun u => L.Wants u ∨ ∃ j, u = .join L.view.rid j i
      hashOnly (engine X (.join i n y entry) (s.on t))
    | _ => pure (.stop, s)
  | .reply i n e entry, s =>
    match s.runs i n with
    | .live L =>
      if L.view.len < L.req.prog.last then do
        match ← hashOnly (advance call X L.req.prog i L.view L.sent e) with
        | none => pure (.stop, { s with runs := put s.runs i n .stopped })
        | some v =>
          let t ← reading i L.req.prog (Live.Wants { L with view := v })
          let o ← hashOnly (Live.send X { L with view := v } t i entry)
          pure (o.1, { s with runs := put s.runs i n (.live o.2) })
      else pure (.stop, { s with runs := put s.runs i n .stopped })
    | _ => pure (.stop, s)
  | .verdict i n y, s =>
    match s.runs i n with
    | .live L => do
      let t ← reading i L.req.prog L.Wants
      hashOnly (engine X (.verdict i n y) (s.on t))
    | _ => pure ((), s)
  | .peek i n late, s =>
    match s.joined i n with
    | some y => do
      let t ← reading i y.1 fun u => ∃ U, u = .seed y.2 U
      hashOnly (engine X (.peek i n late) (s.on t))
    | none => pure (none, s)
  | c, s => hashOnly (engine X c s)

/-- Answers each read from the values `t` for the program of the reader, and hands calls of the hash on. -/
def give (t : G.Program → G.Answers) : (c : G.Ask) → Prog G.Hash (Hash.Ans G) (Ask.Ans G c)
  | .inl z => call z
  | .inr y => pure (t y.2.1 y.2.2)

/-- The calls of an environment, with the tables `t` in each call that names known streams. -/
def naming (t : G.Program → G.Table) : (c : G.Call) → Prog G.Call (Call.Ans G) (Call.Ans G c)
  | .fix _ => call (R := Call.Ans G) (.fix t)
  | c => call c

/-- The program of the run that a call moves. -/
def Call.program (X : G.Profile) (s : G.Real) : G.Call → Option G.Program
  | .start _ x _ => (X.parse x).map (·.prog)
  | .join i n .. | .reply i n .. | .verdict i n _ =>
    match s.runs i n with
    | .joining L | .live L => some L.req.prog
    | _ => none
  | .peek i n _ => (s.joined i n).map (·.1)
  | _ => none

/-- Each request of the profile has a program of the shape that `Statement.Rules` asks for. -/
def Profile.Shaped (X : G.Profile) : Prop := ∀ x y, X.parse x = some y → y.prog.Shape X

/-- The calls of an environment in which an honest party may read streams. -/
def Call.reads : G.Call → Bool
  | .start .. | .join .. | .reply .. | .verdict .. | .peek .. => true
  | _ => false

/-- The call is a start. -/
def Call.starts : G.Call → Bool
  | .start .. => true
  | _ => false

/-- A bound on the reads under one key in a step: one more than the number of holders for a pair key, and one for each other key. -/
def perKey : G.KeyName → ℕ
  | .inr (.inl _) => Fintype.card G.H + 1
  | _ => 1

end Setting
namespace Keyed
open Setting

/-- **A step in query form is a step of the engine** on the table for the program of its run. The premise on the shape says that values
which a party knows read no seed that it lacks. The claim leaves out the call that names streams, which reads nothing. -/
def StepAgrees : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (t : G.Program → G.Answers) (P : G.Program), P.Shape X →
  ∀ (s : G.Real) (c : G.Call), (∀ k, c ≠ .fix k) → (∀ P', c.program X s = some P' → P' = P) →
  (fun r => (r.1, r.2.on (t P).table)) <$> (asks X c s).via (give t) = engine X c (s.on (t P).table)

/-- **The query form is the engine.** Let the reads be answered from a table for each program, and let these tables agree with one table
`h` under the hidden keys. Then each environment runs as one program with the honest parties in query form and with those of
`Statement.Real` on these tables. -/
def Agrees : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile), X.Shaped → ∀ (t : G.Program → G.Answers) (h : G.Answers),
  (∀ P u, u.key ∈ hiddenKeys {G.plus} → t P u = h u) → ∀ (t₀ : G.Table) (α : Type) (A : Prog G.Call (Call.Ans G) α),
  (Prod.fst <$> A.serve (asks X) (.first t₀)).via (give t) =
    Prod.fst <$> (A.via (naming fun P => (t P).table)).serve (engine X) (.first h.table)

/-- **Own keys.** On each path each read comes from an honest holder that has the key of the label, and it names a program of the
profile. -/
def OwnKeys : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (t₀ : G.Table) (α : Type) (A : Prog G.Call (Call.Ans G) α),
  (A.serve (asks X) (.first t₀)).Calls (Sum.elim (fun _ => false) fun y =>
    y.1 ∈ G.corrupt ∨ ¬ Has y.1 y.2.2.key ∨ ¬ ∃ x r, X.parse x = some r ∧ r.prog = y.2.1) 0

/-- **Reads of one key.** A step asks at most `perKey a` times for labels of the key `a`, and only in the calls that `Call.reads` marks. -/
def StepReads : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (c : G.Call) (s : G.Real) (a : G.KeyName),
  (asks X c s).Calls (Sum.elim (fun _ => false) fun y => y.2.2.key = a)
    (if c.reads then perKey a else 0)

end Keyed
end SeedEngine
