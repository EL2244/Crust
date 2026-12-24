import Model.AX.Set
import Model.AM.Eng
import Model.PM.End
/-! The game over ideal channels, with adaptive corruption. -/
namespace E2E.AL
open Lean.Grind MM Fields Classical Skel E2E.AD

/-- A call of the vault, with the sizes of the committees of its run (read by new alone), or the corruption of places (run, place) with
the disks of the parties ps. -/
inductive VQA
  | q (x : VQ) (N : Nat × Nat)
  | corruption (pl : List (Nat × Id)) (ps : List Party)
inductive VAA
  | a (x : VA)
  | opened (str : List Om) (disks : List Vec)
abbrev LQA := Bytes ⊕ (Nat × NQ)
abbrev LAA := Y ⊕ EA
def upQ (N : Nat × Nat) : LQ → LQA
  | .inl x => .inl x | .inr (n, .init R) => .inr (n, .init R N) | .inr (n, .act x) => .inr (n, .act x)
def liftE {α : Type} (N : Nat × Nat) : Prog LQ LA α → Prog LQA LAA α
  | .ret x => .ret x
  | .ask q k => .ask (upQ N q) fun a => match a with
    | .inl y => liftE N (k (.inl y)) | .inr (.out o) => liftE N (k (.inr o)) | .inr (.opened _) => Prog.fail
  | .coin d k => .coin d fun b => liftE N (k b)
def corruptionAll : List (Nat × Id) → Prog LQA LAA (List Om)
  | [] => .ret []
  | x :: l => .ask (.inr (x.1, .corruption x.2)) fun a => match a with | .inr (.opened ω) => (corruptionAll l).map (ω :: ·) | _ => Prog.fail
/-- The vault, whose last call is judged by G. -/
noncomputable def vaultN (G : End) (E : Env) (s : VSt) : VQ → Prog LQ LA (VA × VSt)
  | .forge _ k M σ => (liftL (G.ver E k M σ)).map fun b => (.bit b, s)
  | x => vault E s x
noncomputable def vaultA (G : End) (E : Env) (s : VSt) : VQA → Prog LQA LAA (VAA × VSt)
  | .q x N => (liftE N (vaultN G E s x)).map fun r => (.a r.1, r.2)
  | .corruption pl ps => (corruptionAll pl).map fun l => (.opened l (ps.map s.disk), s)
noncomputable def lowA (S : Sys NQ EA) (n : Nat) : Sys LQA LAA := par (oracleH EA) (ansR (vec S n))
noncomputable def vaultSysA (G : End) (E : Env) (S : Sys NQ EA) (n : Nat) : Sys VQA VAA := over (vaultA G E) .init (lowA S n)

/-- A command, or the corruption of party i in all descriptions of D. -/
inductive CmdA
  | c (x : Cmd)
  | corrupt (D : Nat → Prop) (i : Fin 128)
/-- What the keys and seeds open, by run and place, and the stored shares. -/
inductive AnsA
  | a (x : Ans)
  | opened (str : List ((Nat × Id) × Om)) (disks : List (Party × Vec))
def liftA {α : Type} (N : Nat × Nat) : Prog VQ VA α → Prog VQA VAA α
  | .ret x => .ret x
  | .ask q k => .ask (.q q N) fun a => match a with | .a y => liftA N (k y) | .opened .. => Prog.fail
  | .coin e k => .coin e fun b => liftA N (k b)
def sizeOf' (U : Setup) (hd : Head) : Nat × Nat := ((U.com hd.desc).N, (U.com hd.newDesc).N)
/-- The sizes of the run that a command may open. -/
def sizes (U : Setup) (s : World) : Cmd → Nat × Nat
  | .first h .. => ((s.procs[h]?).map fun P => sizeOf' U P.hd).getD (0, 0)
  | .peek hd .. => sizeOf' U hd
  | _ => (0, 0)
/-- A party that is corrupted says nothing. All other steps test the flag dead of the process. -/
def Barred (U : Setup) (s : World) : Cmd → Prop
  | .say h _ => ∃ P, s.procs[h]? = some P ∧ (U.com P.p.1).cor P.p.2 = true
  | _ => False
noncomputable def ctrl1 (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) (x : Cmd) : CP :=
  if Barred U s x then quiet s else ctrl U cap E named s x
section
variable (U : Setup) (D : Nat → Prop) (i : Fin 128) (s : World)
/-- p is corrupted. -/
def Hits (p : Party) : Prop := p.2 = i ∧ D p.1 ∧ U.Can (p.1, i)
/-- The places that are corrupted, the parties among them that have written, and the world after the corruption. -/
noncomputable def placesOf : List (Nat × Id) := s.runs.zipIdx.flatMap fun r =>
  (if Hits U D i (r.1.hd.desc, i) then [(r.2, oldId i)] else []) ++ if Hits U D i (r.1.hd.newDesc, i) then [(r.2, newId i)] else []
noncomputable def writers : List Party :=
  s.log.filterMap fun e => match e with | .wrote _ p _ => if Hits U D i p then some p else none | _ => none
noncomputable def killed : World := { s with procs := s.procs.map fun P => if Hits U D i P.p then { P with dead := true } else P }
end
noncomputable def ctrlA (cap : Caps) (E : Env) (named : Bool) (z : Setup × World) : CmdA → Prog VQA VAA (AnsA × (Setup × World))
  | .c x => (liftA (sizes z.1 z.2 x) (ctrl1 z.1 cap E named z.2 x)).map fun r => (.a r.1, (z.1, r.2))
  | .corrupt D i => .ask (.corruption (placesOf z.1 D i z.2) (writers z.1 D i z.2)) fun a => match a with
    | .opened l d => .ret (.opened ((placesOf z.1 D i z.2).zip l) ((writers z.1 D i z.2).zip d), (z.1.addOn D i, killed z.1 D i z.2))
    | .a _ => Prog.fail

abbrev AdvA (α : Type) := Env → Prog CmdA AnsA α
/-- The end reads the output, the committees at the end and the world. -/
abbrev FinA (α : Type) := α → Setup → World → Prog VQ VA Bool
noncomputable def progA (U : Setup) (cap : Caps) (named : Bool) {α : Type} (A : AdvA α) (fin : FinA α) (E : Env) : Prog VQA VAA Bool :=
  ((A E).via (ctrlA cap E named) (U, {})).bind fun r => liftA (0, 0) (fin r.1 r.2.1 r.2.2)
noncomputable def playA (G : End) (U : Setup) (cap : Caps) (named : Bool) {α : Type} (A : AdvA α) (fin : Env → FinA α)
    (S : Sys NQ EA) : Rat := envLaw.E fun E => ((progA U cap named A (fin E) E).out (vaultSysA G E S cap.run)).Pr id
noncomputable def forgedA (G : End) : FinA (Key × Bytes × Bytes) := fun o _ s => forgedN G o s
noncomputable def succUFA (G : End) (U : Setup) (cap : Caps) (named : Bool) (A : AdvA (Key × Bytes × Bytes)) : Rat :=
  playA G U cap named A (fun _ => forgedA G) engA

/-- Calls of H, and all other commands. -/
def CmdA.isHash : CmdA → Nat | .c x => x.isHash | .corrupt .. => 0
def CmdA.isMsg : CmdA → Nat | .c x => x.isMsg | .corrupt .. => 1
def WithinI {α : Type} (A : AdvA α) (qH qM : Nat) : Prop :=
  ∀ E, Prog.Budget CmdA.isHash (A E) qH ∧ Prog.Budget CmdA.isMsg (A E) qM
theorem cor_addOn {U : Setup} {D i} {p : Party} :
    ((U.addOn D i).com p.1).cor p.2 = true ↔ (U.com p.1).cor p.2 = true ∨ Hits U D i p := by
  simp [Setup.addOn, Setup.recor, Hits]

end E2E.AL
