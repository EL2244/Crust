import Sponge.PathA
/-! SHAKE128 on one block: the test, the invariant, and the oracle on blocks. -/
namespace MlDsa.Sponge
open Skel Classical
open Problems (Y bytesOf unifT)

def Sim.states (s : Sim) : List St := s.pairs.flatMap fun e => [e.1, e.2]
/-- The oracle on blocks: the first bytes of the value at (d, M, i) are block i of the output of d on M. -/
abbrev Blocks := Prog XQ St
def front (r : Nat) (s : St) : Bytes := ((List.finRange 200).take r).map fun i => (s i).val

/-- The call makes a node of SHAKE128. -/
def Sim.makes (s : Sim) (L : Nat) (p : PQ) : Prop := p.1 = true ∧ ∃ q, capped L s p.2 = some q ∧ is128 q = true
/-- The last 32 bytes are not zero. A node of SHAKE128 is no state of the table, and does not have the last 64 bytes of a node of the
other kind; any other answer has last 64 bytes that are new. -/
def NewS (L : Nat) : Test := fun s p a => inner a ≠ inner zero ∧
  if s.makes L p then a ∉ p.2 :: s.states ∧ ∀ n ∈ s.nodes, is128 n.2 = false → wide a ≠ wide n.1
  else wide a ∉ (p.2 :: s.states).map wide
theorem capped_some {L s x q} : capped L s x = some q ↔ follow s x = some q ∧ q.length ≤ L := by
  simp only [capped, Option.filter_eq_some_iff, decide_eq_true_eq]
def meets (n : St × List Bytes) (x : St) : Prop := if is128 n.2 then n.1 = x else wide n.1 = wide x
/-- x follows a node, or is a first block of SHAKE128, and q leads to its image. -/
def Sim.Leads (s : Sim) (x : St) (q : List Bytes) : Prop :=
  (∃ n ∈ s.nodes, meets n x ∧ q = n.2 ++ [diff x n.1]) ∨ inner x = inner zero ∧ is128 [diff x zero] = true ∧ (parse [diff x zero]).isSome ∧ q = [diff x zero]
structure InvS (L : Nat) (s : Sim) : Prop where
  ins : (s.pairs.map (·.1)).Nodup
  outs : (s.pairs.map (·.2)).Nodup
  root : (zero, []) ∈ s.nodes
  paths : (s.nodes.map (·.2)).Nodup
  apart : ∀ n ∈ s.nodes, ∀ m ∈ s.nodes, is128 m.2 = false → wide n.1 = wide m.1 → n = m
  once : (s.nodes.map (·.1)).Nodup
  flat : ∀ n ∈ s.nodes, is128 n.2 = false → ∀ b ∈ n.2, Flat b
  tall : ∀ n ∈ s.nodes, is128 n.2 = true → ∃ M i, M.length < 168 ∧ n.2 = path (.shake128, M, i)
  next : ∀ e ∈ s.pairs, ∀ q, s.Leads e.1 q → q.length ≤ L → (e.2, q) ∈ s.nodes
  from_ : ∀ n ∈ s.nodes, n = (zero, []) ∨ inner n.1 ≠ inner zero ∧ ∃ x, (x, n.1) ∈ s.pairs ∧ s.Leads x n.2

def chunk (p : XQ) : Blocks Y :=
  let r := rate p.1
  .ask (p.1, p.2.1, 64 * p.2.2 / r) fun a => .ask (p.1, p.2.1, (64 * p.2.2 + 63) / r) fun b =>
    .ret fun i => (if (64 * p.2.2 + i) / r = 64 * p.2.2 / r then a else b) (.ofNat 200 ((64 * p.2.2 + i) % r))
def onBlocks {α : Type} : Orc α → Blocks α
  | .ret a => .ret a
  | .ask p k => (chunk p).bind fun y => onBlocks (k y)
  | .coin d k => .coin d fun b => onBlocks (k b)
/-- The simulator, which reads one block. -/
noncomputable def Sim.stepB (next : Rule) (s : Sim) : PQ → Blocks (St × Sim)
  | (true, x) => match s.pairs.find? (·.1 = x) with
    | some e => .ret (e.2, s)
    | none => .coin (unifT St) fun u => match next s x with
      | none => .ret (u, { s with pairs := (x, u) :: s.pairs })
      | some p => ((parse p).elim (Prog.ret []) fun q => Prog.ask q fun v => .ret (front (rate q.1) v)).map fun b =>
        (over b u, ⟨(x, over b u) :: s.pairs, (over b u, p) :: s.nodes⟩)
  | (false, y) => match s.pairs.find? (·.2 = y) with
    | some e => .ret (e.1, s)
    | none => .coin (unifT St) fun u => .ret (u, { s with pairs := (u, y) :: s.pairs })
noncomputable def bothB (next : Rule) (New : Test) (s : Sim) : XQ ⊕ PQ → Blocks ((Y ⊕ St) × Sim)
  | .inl p => (chunk p).map fun y => (.inl y, s)
  | .inr p => (s.stepB next p).bind fun r => if s.Fresh New p r.1 then .ret (.inr r.1, r.2) else Prog.fail
end MlDsa.Sponge
