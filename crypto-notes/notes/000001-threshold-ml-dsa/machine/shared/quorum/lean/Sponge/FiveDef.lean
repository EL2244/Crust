import Sponge.Sim
/-! Five functions: long inputs of SHAKE128 stand for SHA3-256 and SHA3-512. The sponge, the paths and the simulator. -/
namespace Threshold.Sponge.Five
open Skel Classical
open E2E (Y bytesOf unifT)

def rate (d : Dom) (M : Bytes) : Nat := if d = .shake128 ∧ 168 ≤ M.length then (if M.getD 168 0 = 0 then 136 else 72) else Sponge.rate d
def padded (d : Dom) (M : Bytes) : Bytes :=
  if d = .shake128 ∧ 168 ≤ M.length then Keccak.pad (rate d M) 0x06 (M.drop 169) else Sponge.padded d M
def sponge (π : St → St) : XQ → Y := fun (d, M, j) =>
  if d = .shake128 ∧ 168 ≤ M.length then fun i => Keccak.over π (rate d M) 0x06 (M.drop 169) (64 * j + i) else Sponge.sponge π (d, M, j)
/-- Bytes; for SHAKE128 one block at most, or 168 zeros, the number of the function, and its input. -/
def Fit (p : XQ) : Prop := IsBytes p.2.1 ∧ (p.1 = .shake128 → p.2.1.length < 168 ∨ ∃ t ≤ 1, ∃ x, p.2.1 = .replicate 168 0 ++ t :: x)

def path : XQ → List Bytes := fun (d, M, i) =>
  blocks (rate d M) ((padded d M).length / rate d M) (padded d M) ++ .replicate i (.replicate 168 0)
def guess (p : List Bytes) : XQ :=
  let b := strip (·.all (· == 0)) p
  let r := if (b.getLastD []).getD 167 0 ≠ 0 then 168 else if (b.getLastD []).getD 135 0 ≠ 0 then 136 else 72
  let P := b.flatMap (·.take r)
  let P := strip (· == 0) (P.dropLast ++ [P.getLastD 0 - 0x80])
  let i := p.length - b.length
  if r = 168 then (.shake128, P.dropLast, i) else if P.getLastD 0 = 0x1F then (.shake256, P.dropLast, i)
  else if P.getLastD 0 = 0x04 then (.cshake, P.dropLast.drop 136, i)
  else (.shake128, .replicate 168 0 ++ (if r = 136 then 0 else 1) :: P.dropLast, i)
def parse (p : List Bytes) : Option XQ := if path (guess p) = p then some (guess p) else none
def block : XQ → Orc Bytes := fun (d, M, i) =>
  ((List.range' (rate d M * i / 64) 4).mapM fun j => Prog.ask (d, M, j) .ret).map fun ys =>
    ((ys.flatMap bytesOf).drop (rate d M * i % 64)).take (rate d M)
/-- A path of SHAKE128 shows in its first block. -/
def is128 (p : List Bytes) : Bool := (p.headD []).getD 167 0 != 0
/-- x is a node of SHAKE128, has the last 64 bytes of another node, or is a first block of SHAKE128. -/
noncomputable def next (s : Sim) (x : St) : Option (List Bytes) :=
  match s.nodes.find? fun n => if is128 n.2 then n.1 = x else wide n.1 = wide x with
  | some n => some (n.2 ++ [diff x n.1])
  | none => if inner x = inner (fun _ => 0) ∧ is128 [diff x fun _ => 0] ∧ (parse [diff x fun _ => 0]).isSome then some [diff x fun _ => 0] else none
variable (L : Nat)
/-- Paths of more than L blocks are dropped. -/
noncomputable def capped (s : Sim) (x : St) : Option (List Bytes) := (next s x).filter (·.length ≤ L)
noncomputable def step (s : Sim) : PQ → Orc (St × Sim)
  | (true, x) => match s.pairs.find? (·.1 = x) with
    | some e => .ret (e.2, s)
    | none => .coin (unifT St) fun u => match capped L s x with
      | none => .ret (u, { s with pairs := (x, u) :: s.pairs })
      | some p => ((parse p).elim (.ret []) block).map fun b => (over b u, ⟨(x, over b u) :: s.pairs, (over b u, p) :: s.nodes⟩)
  | (false, y) => match s.pairs.find? (·.2 = y) with
    | some e => .ret (e.1, s)
    | none => .coin (unifT St) fun u => .ret (u, { s with pairs := (u, y) :: s.pairs })
noncomputable def joined {C R F : Type} (xof : XQ → C) (get : R → Option Y) (T : List (St × St)) (A : Prog (C ⊕ PQ) (R ⊕ St) F) : Prog C R F :=
  (A.via (fun s => fun
    | .inl c => .ask c fun a => .ret (.inl a, s)
    | .inr p => (lift xof get (step L s p)).map fun r => (.inr r.1, r.2)) (Sim.start T)).map (·.1)
end Threshold.Sponge.Five
