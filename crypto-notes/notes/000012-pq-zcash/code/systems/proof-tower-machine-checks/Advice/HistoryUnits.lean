import LedgerRules.HiddenChildVerifier
/-! The parts of the history proof's verifier that repeat in four lanes. Nothing here is trusted.
A unit u lies in lane u % 4; units rise in the order in which the verifier meets them. -/
namespace Advice.HistoryUnits
open CompiledCircuits HiddenChild

abbrev Units := Std.HashMap Nat (Nat × Nat)
def blockWords (b : Nat) : List Nat := List.range' (256 * b + 166) 22
def put (m : Units) (u : Nat) (l : List Nat) : Units := l.zipIdx.foldl (fun m x => m.insert x.1 (u, x.2)) m

/-- Units from first on: the twelve layers; then for each level the four stratum words and the queries. Gives the units of the variables and the next unit. -/
def ofVariables (S : Sh) (first : Nat) : Units × Nat := Id.run do
  let s := run S false; let o := S.LR + lgc S.J
  let starts := s.sp.toList.zipIdx.filterMap fun (x, i) => if x.hi then some (i + 1) else none  -- round r + 1 starts at step starts[r]
  let mut m : Units := {}
  for k in [0:12] do
    let a := starts[o + 16 + (o + 13) * k]!; let b := starts[o + 16 + (o + 13) * (k + 1)]!
    let copies := if k = 0 then List.range' (256 * 3 + 193) 3 ++ List.range' (256 * 4 + 193) 57 else (List.range 20).flatMap fun j => List.range' (256 * (20 * k + j - 15) + 193) 3
    m := put m (first + k) (copies ++ (s.sp.toList.extract a b).flatMap (blockWords ·.b))
  let mut u := first + 12
  let mut log := s.log.toList.dropWhile (·.1 ≠ "stratum")
  for x in s.sp.toList.filter (!·.ix.isEmpty) do
    let q := x.ix.flatMap (·.qs); let d := S.lv[x.l]!.2.2.1; let groups := d / 3 + d % 3 + (S.LR - 2) / 3
    for (w, k) in (log.take 4).zipIdx do m := put m (u + k) [w.2.1, w.2.1 + 1]
    log := log.drop 4; u := u + 4
    for y in q do
      if y.j < q.length / 4 * 4 then
        m := put m (u + y.j) ((log.take groups).flatMap (fun w => List.range' w.2.1 3) ++ (y.c0 :: y.cs ++ MaskedVerifierText.blks y.gs).flatMap blockWords)
      log := log.drop groups
    u := u + q.length / 4 * 4
  return (m, u)

/-- Chains of 32 squarings, cut into four runs of eight: the registers that start the runs, with unit (first + lane) and name.
A chain of conjugates starts from a copy; a chain of bar has the mark 1 and exchanges coordinates.
Also the value of each layer's round constant, whose row differs from layer to layer; it is the third factor after two message values. -/
def seeds (p : Prog) (m : Units) (first : Nat) : List (Nat × Nat × Nat) := Id.run do
  let n := p.ops.size
  let mut depth := Array.replicate n 0   -- of a squaring in its chain, from 1
  let mut root := Array.replicate n 0    -- the first squaring of the chain
  let mut length : Std.HashMap Nat Nat := {}
  let mark : Nat → Nat := fun r => match p.ops[r]! with | .app (.cst c) _ => c.toNat | _ => 2
  for r in [0:n] do
    if let .app .fdot [a, b, c, a', b', c', z0, z1, z2, k] := p.ops[r]! then
      if [a, b, c] == [a', b', c'] && [z0, z1, z2].all (mark · == 0) then
        let before := match p.ops[a]! with
          | .out 0 t => if 0 < depth[t]! && (match p.ops[t]! with | .app _ l => l.getLast? == some k | _ => false) then some t else none
          | _ => none
        let t := before.elim r (root[·]!); let e := before.elim 1 (depth[·]! + 1)
        depth := depth.set! r e; root := root.set! r t; length := length.insert t (max e (length.getD t 0))
  let unitOf : Nat → Option Nat := fun r => match p.ops[r]! with | .app (.var i) _ => m[i]?.map (·.1) | _ => none
  let mut out := []
  for r in [0:n] do
    match p.ops[r]! with
    | .out j t =>
      let e := depth[t]!; let all := length.getD root[t]! 0
      if 0 < e ∧ all = 31 ∧ e % 8 = 0 then out := (r, first + e / 8, 4 * root[t]! + j) :: out
      if 0 < e ∧ all = 32 ∧ e % 8 = 1 then out := (r, first + 4 + e / 8, 4 * root[t]! + j) :: out
    | .app .fdot l =>
      if depth[r]! = 1 ∧ length.getD r 0 = 31 then out := (l.take 3).zipIdx.map (fun (a, j) => (a, first, 4 * r + j)) ++ out
      if l.length = 16 then if let (some (u :: _), .out 0 _) := ((l.take 6).mapM unitOf, p.ops[l[6]!]!) then
        out := ((l.drop 6).take 3).zipIdx.map (fun (a, j) => (a, u, j)) ++ out
    | _ => pure ()
  return out
end Advice.HistoryUnits
