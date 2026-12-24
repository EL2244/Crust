import NistP.Cores.P521Avx2.Carve
import Std.Data.HashMap
/-! # Parts of the core as calls (not trusted: the result is compared with the core) -/
namespace NistP.Routines.Avx2521
open Isa Isa.Sym NistP.Halves

/-- A call of `g` on the nodes `ins`, and statements `more` on its results (node 0 is the first result).  The results and then the statements
replace the nodes `outs`, where 0 stands for none. -/
structure Graft where
  g : Nat
  ins : List Nat
  width : Nat
  more : List Stmt
  outs : List Nat
  deriving Inhabited

/-- Without the statements that no result needs. -/
def prune (f : Fn) : Fn := Id.run do
  let mut (live, keep, i) : Std.HashMap Nat Unit × List (Nat × Stmt) × Nat := ({}, [], f.nIn + width f.body)
  for a in f.outs do if let .n k := a then live := live.insert k ()
  for s in f.body.reverse do
    i := i - s.width
    if (List.range' i s.width).any live.contains then
      keep := (i, s) :: keep
      for a in s.atoms do if let .n k := a then live := live.insert k ()
  let mut (ρ, out, j) : Std.HashMap Nat Nat × Array Stmt × Nat := ({}, #[], f.nIn)
  for (a, s) in keep do
    out := out.push (renStmt (fun | .n k => .n (ρ.getD k k) | a => a) s)
    for d in [0:s.width] do ρ := ρ.insert (a + d) (j + d)
    j := j + s.width
  return ⟨f.nIn, out.toList, f.outs.map fun | .n k => .n (ρ.getD k k) | a => a⟩

/-- Each call follows its last argument; the last call gives the results of `f`. -/
def graft (f : Fn) (l : List Graft) : Fn := Id.run do
  let mut (ρ, fixed, out, j, i, l) : Std.HashMap Nat Nat × Std.HashMap Nat Nat × Array Stmt × Nat × Nat × List Graft := ({}, {}, #[], f.nIn, f.nIn, l)
  for s in f.body.map some ++ [none] do
    while l.head?.any fun e => e.ins.all (· < i) && (s.isNone || !e.outs.isEmpty) do
      let e := l.head!
      out := out.push (.app e.g (e.ins.map fun k => .n (fixed.getD k (ρ.getD k k))) e.width)
      for t in e.more do out := out.push (renStmt (fun | .n k => .n (j + k) | a => a) t)
      for (k, n) in e.outs.zipIdx do if k != 0 then fixed := fixed.insert k (j + n)
      (j, l) := (j + e.width + e.more.length, l.tail)
    if let some s := s then
      out := out.push (renStmt (fun | .n k => .n (fixed.getD k (ρ.getD k k)) | a => a) s)
      for d in [0:s.width] do ρ := ρ.insert (i + d) (j + d)
      (i, j) := (i + s.width, j + s.width)
  return prune ⟨f.nIn, out.toList, nodes (j - f.outs.length) f.outs.length⟩

/-- The scalar (two bits, 104 digits and nine words; each digit also cut to five bits, and shifted up by 27), the limbs of the point, the carries
and the result. -/
def grafts : List (List Nat) → List Graft
  | [scalar, limbs, fin] :: bits :: digits :: raised :: point :: last :: carries =>
    ⟨scalar, List.range 9, 115, (List.range 104).flatMap fun j => [.cat [⟨.n (2 + j), 0, 5⟩], .cat [⟨.c 0, 0, 27⟩, ⟨.n (115 + 2 * j), 0, 5⟩]],
      bits ++ List.replicate 113 0 ++ (digits.zip raised).flatMap fun e => [e.1, e.2]⟩ :: ⟨limbs, List.range' 9 27, 54, [], point⟩ ::
    carries.map (fun c => ⟨c.headD 0, c.tail.take 18, 18, [], c.drop 19⟩) ++ [⟨fin, last, 27, [], []⟩]
  | _ => []

end NistP.Routines.Avx2521
