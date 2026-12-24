import Sponge.Def
import Game.Bytes
/-! The simulator: it answers calls of the permutation, and asks the two functions. -/
namespace MlDsa.Sponge
open Skel Classical
open Problems (Y bytesOf unifT)

/-- The last 32 and the last 64 bytes. -/
def inner (s : St) : List (Fin 256) := ((List.finRange 200).drop 168).map s
def wide (s : St) : List (Fin 256) := ((List.finRange 200).drop 136).map s
/-- The block of 168 bytes that leads from z to x. -/
def diff (x z : St) : Bytes := ((List.finRange 200).take 168).map fun i => (x i ^^^ z i).val
def blocks (r : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | n + 1, P => (P.take r ++ .replicate (168 - r) 0) :: blocks r n (P.drop r)
def strip {α : Type} (z : α → Bool) (l : List α) : List α := (l.reverse.dropWhile z).reverse
/-- u with b over its first bytes. -/
def over (b : Bytes) (u : St) : St := fun i => .ofNat 256 (b.getD i (u i))

/-- The pairs of the permutation, and the states that blocks lead to from the zero state. -/
structure Sim where
  pairs : List (St × St)
  nodes : List (St × List Bytes)
def Sim.start : Sim := ⟨[], [(fun _ => 0, [])]⟩
/-- The blocks that lead to the image of x, if x follows a node. -/
abbrev Rule := Sim → St → Option (List Bytes)

/-- The blocks that lead to block i of the output of d on M. -/
def path : XQ → List Bytes := fun (d, M, i) => blocks (rate d) ((padded d M).length / rate d) (padded d M) ++ .replicate i (.replicate 168 0)
/-- A path of SHAKE128 shows in its first block. -/
def is128 (p : List Bytes) : Bool := (p.headD []).getD 167 0 != 0
def guess (p : List Bytes) : XQ :=
  let d := if is128 p then .shake128 else .shake256
  let b := strip (·.all (· == 0)) p
  let P := b.flatMap (·.take (rate d))
  (d, (strip (· == 0) (P.dropLast ++ [P.getLastD 0 - 0x80])).dropLast, p.length - b.length)
def parse (p : List Bytes) : Option XQ := if path (guess p) = p then some (guess p) else none
/-- Block i of the output, from four chunks. -/
def block : XQ → Orc Bytes := fun (d, M, i) =>
  ((List.range' (rate d * i / 64) 4).mapM fun j => Prog.ask (d, M, j) .ret).map fun ys =>
    ((ys.flatMap bytesOf).drop (rate d * i % 64)).take (rate d)
/-- x is a node of SHAKE128, has the last 64 bytes of another node, or is a first block of SHAKE128. -/
noncomputable def follow : Rule := fun s x =>
  match s.nodes.find? fun n => if is128 n.2 then n.1 = x else wide n.1 = wide x with
  | some n => some (n.2 ++ [diff x n.1])
  | none => if inner x = inner (fun _ => 0) ∧ is128 [diff x fun _ => 0] ∧ (parse [diff x fun _ => 0]).isSome then some [diff x fun _ => 0] else none
/-- Paths of more than L blocks are dropped. -/
noncomputable def capped (L : Nat) : Rule := fun s x => (follow s x).filter (·.length ≤ L)
noncomputable def Sim.step (next : Rule) (s : Sim) : PQ → Orc (St × Sim)
  | (true, x) => match s.pairs.find? (·.1 = x) with
    | some e => .ret (e.2, s)
    | none => .coin (unifT St) fun u => match next s x with
      | none => .ret (u, { s with pairs := (x, u) :: s.pairs })
      | some p => ((parse p).elim (.ret []) block).map fun b => (over b u, ⟨(x, over b u) :: s.pairs, (over b u, p) :: s.nodes⟩)
  | (false, y) => match s.pairs.find? (·.2 = y) with
    | some e => .ret (e.1, s)
    | none => .coin (unifT St) fun u => .ret (u, { s with pairs := (u, y) :: s.pairs })

variable {C R F α : Type} (xof : XQ → C) (get : R → Option Y)
/-- Queries to the two functions as commands of a game. -/
def lift : Orc α → Prog C R α
  | .ret a => .ret a
  | .ask p k => .ask (xof p) fun a => match get a with | some y => lift (k y) | none => Prog.fail
  | .coin d k => .coin d fun b => lift (k b)
/-- A with the simulator in the place of the permutation. -/
noncomputable def joined (L : Nat) (A : Prog (C ⊕ PQ) (R ⊕ St) F) : Prog C R F :=
  (A.via (fun s => fun
    | .inl c => .ask c fun a => .ret (.inl a, s)
    | .inr p => (lift xof get (s.step (capped L) p)).map fun r => (.inr r.1, r.2)) Sim.start).map (·.1)
end MlDsa.Sponge
