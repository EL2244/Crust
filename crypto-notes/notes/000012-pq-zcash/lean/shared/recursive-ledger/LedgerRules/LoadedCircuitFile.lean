import LedgerRules.ExpandedCircuit
/-! The circuit file that the prover loads (fields id, zb, used, nw, kb, tb, lanes, cap; 32 repeated and 32 plain matrices), its rows, and the test that the expanded circuit has the same K-rows. -/
namespace CompiledCircuits
open TowerField RowChecker
variable (b : ByteArray)
def offs : Array Nat := ((List.range 64).scanl (fun o _ => o + 2 + wd b o + 4 * wd b (o + 1)) 8).toArray
/-- row r of the matrix at o; blocks from tb on are moved by y; blocks are counted from zb -/
def rowC (o r y : Nat) : Lc := let a := if r = 0 then 0 else wd b (o + 1 + r)
  (List.range' a (min (wd b (o + 2 + r) - a) b.size)).map fun i => let p := o + 2 + wd b o + 4 * i; let x := wd b p
    ((if x / 256 < wd b 5 then x else x + 256 * y) - 256 * wd b 1, ⟨.ofNat 64 (wd b (p + 1)), .ofNat 64 (wd b (p + 2)), .ofNat 64 (wd b (p + 3))⟩)
/-- matrix s: 2^kb copies of each repeated row, then the plain rows -/
def matC (O : Array Nat) (k s R : Nat) : Lc := let n := wd b O[s]! * k
  if R < n then rowC b O[s]! (R / k) (R % k) else if R - n < wd b O[32 + s]! then rowC b O[32 + s]! (R - n) 0 else []
def glueC : Glue := let O := offs b; let k := 2 ^ min (wd b 4) 13; let M := matC b O k
  let rs := fun (l : List Nat) => List.range (min (l.foldl (fun m s => max m (wd b O[s]! * k + wd b O[32 + s]!)) 0) 1048576)
  ⟨(rs [0, 1, 2]).map fun R => (M 0 R, M 1 R, M 2 R), (rs [3]).map (M 3), (rs (8 :: List.range' 16 16)).map fun R => ((List.range 8).map fun i => (M (16 + i) R, M (24 + i) R), M 8 R)⟩
def rowsG (g : Glue) : List Row := g.mul.map (fun r => ⟨[(r.1, r.2.1)], r.2.2⟩) ++ g.lin.map (⟨[], ·⟩) ++ g.dot.map fun r => ⟨r.1, r.2⟩
def sub' (A B : Array Row) : Bool := let i := index B; A.all fun r => B[i.find r]? = some r
/-- every byte is read, no other matrix has a row, no bound above is met; same blocks, words and K-rows as x -/
def loads (x : Xp) (n : Nat) : Bool := let O := offs b
  8 * O[64]! = b.size && wd b 4 ≤ 13 && wd b 6 = 1 && (List.range 32).all (fun s => let m := wd b O[s]! * 2 ^ wd b 4 + wd b O[32 + s]!; if s < 4 ∨ s = 8 ∨ 16 ≤ s then m ≤ 1048576 else m = 0) &&
    (List.range 64).all (fun s => let o := O[s]!; let n := wd b o; (List.range n).all (fun r => r = 0 ∨ wd b (o + 1 + r) ≤ wd b (o + 2 + r)) && wd b (o + 1) = if n = 0 then 0 else wd b (o + 1 + n)) &&
    wd b 2 = wd b 1 + x.NB && wd b 3 = x.nwd && let A := (⟨[], []⟩ :: (rowsG (glueC b)).flatMap parts).toArray; let T := table x n; sub' A T && sub' T A
end CompiledCircuits
