import LargeTables.Statement.Engine.Real
import LargeTables.Statement.Engine.Rules

/-! # The engine for large groups: the functionality

The functionality has two sides. Honest parties store wires, draw salts, join with their private values and read results (User). The adversary makes the
calls of Adv. It sees requests, names and salts, who has joined, the points of C' on stored wires and the private values of honest members of C', and
nothing else. At the first pass on a name it
names a shift for each source and mask and the points of C' on each output. Only then does the functionality draw the hidden values, so nothing can
depend on them before. It forms the last digest itself, by the chain from the name over replies that the adversary names. So a digest descends from
its name, which key generation needs. The adversary can form this digest before it names the shifts. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

namespace Setting
variable (G : Setting)
/-- Calls of honest parties. -/
inductive User
  | store (ρ : G.Rg) (l : G.Stored ρ) (y : G.H → G.P ρ) | draw (i : G.H) | start (i : G.H) (x : G.Name) (priv : G.Priv) | result (i : G.H) (n : ℕ)
@[reducible] def User.Ans : G.User → Type
  | .store .. => Unit | .draw _ => Option G.Dg | .start .. => Option (G.Dg × ℕ) | .result .. => Option (G.Dg × G.Outs)
/-- A point of each holder on each wire of a program. -/
abbrev Vectors := (ρ : G.Rg) → G.Wire ρ → G.H → G.P ρ
/-- Calls of the adversary. -/
inductive Adv
  | hash (z : G.Hash)
  /-- The set-up stands, and parties may draw salts. -/
  | ready
  /-- The points of C' on stored wires. -/
  | points
  /-- The private values of a run of a member of C'. -/
  | chosen (i : G.H) (n : ℕ)
  /-- *Pass,* with the public replies that give the digest. The shifts and the points of C' are read at the first pass on a name. -/
  | pass (i : G.H) (n : ℕ) (replies : List G.Pub) (shift : G.Vals) (points : G.Vectors)
@[reducible] def Adv.Ans : G.Adv → Type
  | .hash z => Hash.Ans G z | .ready | .pass .. => Unit | .points => G.Store | .chosen .. => G.Priv
abbrev Both := G.User ⊕ G.Adv
abbrev Both.Ans : G.Both → Type := Two (User.Ans G) (Adv.Ans G)

/-- The record of a name: its input and program, the private values of those who have joined, and the digest of the first pass. -/
structure Record where (x : G.Name) (prog : G.Program) (priv : G.H → Option G.Priv := fun _ => none) (first : Option G.Dg := none)
structure Func where
  ready : Prop := False
  store : G.Store := fun _ _ => none
  salts : G.Salts := {}
  /-- The name of a run, and its digest once it has passed. -/
  (joined passed : G.H → ℕ → Option G.Dg := fun _ _ => none)
  records : G.Dg → Option G.Record := fun _ => none
  /-- The outputs of all holders, by last digest. -/
  made : G.Dg → Option (G.H → G.Outs) := fun _ => none

variable {G} (C C' : Finset G.H)
/-- The outputs that j gets, or would get at its pass. -/
def Func.outs (s : G.Func) (j : G.H) (g : G.Dg) : G.Outs := ((s.made g).map (· j)).getD fun _ _ => none
/-- The outputs that i holds from its own passes. -/
def Func.held (s : G.Func) (i : G.H) (g : G.Dg) : G.Outs := if ∃ n, s.passed i n = some g then s.outs i g else fun _ _ => none
/-- The digest after these public replies. -/
def descend : List G.Pub → ℕ → G.Dg → G.Code G.Dg
  | [], _, g => pure g
  | e :: l, r, g => do let a : G.Dg × G.Coins ← call (Hash.chain r g e); descend l (r + 1) a.1

namespace Program
variable (P : G.Program)
/-- The hidden values: a uniform element of the domain of each wire, and uniform bits for each lift. -/
def pieces : PMF G.Vals := do
  let m ← unif ((ρ : G.Rg) → (x : G.Wire ρ) → (P.shape ρ x).domain)
  pure (fun ρ x => m ρ x, ← unif _)
/-- The start of the run: given wires from their points, and sources, masks and bits from hidden or private values plus shifts. -/
def start (given : G.Vectors) (priv : G.H → G.Priv) (piece shift : G.Vals) : G.Vals :=
  (fun ρ x => match P.role ρ x with
    | .stored _ | .carried .. => (P.shape ρ x).values univ (given ρ x)
    | .known y => y
    | .drawn | .kept _ => piece.1 ρ x + shift.1 ρ x
    | .chosen feed => ∑ p ∈ univ \ C', feed p (priv p) + shift.1 ρ x
    | _ => 0, piece.2 + shift.2)
/-- The shifts lie in the domains. -/
def Within (shift : G.Vals) : Prop := ∀ ρ x, P.slice (.prog x) ≠ 0 → shift.1 ρ x ∈ (P.shape ρ x).domain
/-- The outputs: the points that the values and the points y of C' fix. -/
def outs (w : G.Vals) (y : G.Vectors) (j : G.H) : G.Outs := fun ρ x =>
  if P.output ρ x then some ((P.shape ρ x).used, (G.kind ρ).fill (P.shape ρ x).used C' (w.1 ρ x) (y ρ x) j) else none
end Program

/-- The side of honest parties. A party joins a name once, and a name has one request. -/
def user (X : G.Profile) : (c : G.User) → G.Func → G.Code (User.Ans G c × G.Func)
  | .store ρ l y, s => pure ((), { s with store := s.store.put ρ l y })
  | .draw i, s => if i ∉ C ∧ s.ready then (fun a => (some a, { s with salts := s.salts.draw i a })) <$> sample (unif G.Dg) else pure (none, s)
  | .start i x priv, s => match X x with
    | none => pure (none, s)
    | some y => if s.salts.newest i = some (y.salt i) ∧ ∀ ρ x, (y.prog.given i s.store (s.held i) ρ x).isSome then (fun rid : G.Dg =>
        let B := (s.records rid).getD { x, prog := y.prog }; let s' := { s with salts := s.salts.spend i }
        if B.x = x ∧ B.priv i = none then (some (rid, s.salts.count i), { s' with
          joined := put s.joined i (s.salts.count i) (some rid), records := update s.records rid (some { B with priv := update B.priv i (some priv) }) })
        else (none, s')) <$> call (Hash.name x)
      else pure (none, s)
  | .result i n, s => pure ((s.passed i n).map fun g => (g, s.outs i g), s)

/-- The side of the adversary. *Pass* needs that all honest holders have joined, and one digest for all. -/
def adversary : (c : G.Adv) → G.Func → G.Code (Adv.Ans G c × G.Func)
  | .hash z, s => (·, s) <$> call z
  | .ready, s => pure ((), { s with ready := True })
  | .points, s => pure (fun ρ l => (s.store ρ l).map fun y j => if j ∈ C' then y j else 0, s)
  | .chosen i n, s => pure (if i ∈ C' then (((s.joined i n).bind s.records).bind (·.priv i)).getD 0 else 0, s)
  | .pass i n replies shift y, s => match s.joined i n, (s.joined i n).bind s.records with
    | some rid, some B => if s.passed i n = none ∧ ∀ j ∉ C, (B.priv j).isSome then do
        let g ← descend replies 0 rid
        if B.first = some g then pure ((), { s with passed := put s.passed i n (some g) })
        else if B.first = none ∧ s.made g = none ∧ B.prog.Within shift then (fun piece =>
          let given : G.Vectors := fun ρ x j => (B.prog.given j s.store (s.outs j) ρ x).getD 0
          let w := B.prog.run (B.prog.start C' given (fun p => (B.priv p).getD 0) piece shift) B.prog.depth
          ((), { s with
            passed := put s.passed i n (some g), records := update s.records rid (some { B with first := some g })
            made := update s.made g (some (B.prog.outs C' w y)) })) <$> sample B.prog.pieces
        else pure ((), s)
      else pure ((), s)
    | _, _ => pure ((), s)

/-- The functionality over the random oracle. -/
def func (X : G.Profile) : Env G.Both (Both.Ans G) :=
  G.oracle.served (fun | .inl c => user C X c | .inr c => adversary C C' c) {}

end Setting
end LargeTables
