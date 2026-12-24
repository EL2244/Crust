import CircuitAlgebra.InstructionSet
import Std.Data.HashMap
/-! The expanded circuit: total parser, glue rows by buckets, the table of K-rows, an untrusted index. -/
namespace CompiledCircuits
open TowerField RowChecker
def le (b : ByteArray) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! o).toNat + 256 * le b (o + 1) n
/-- word i, little-endian; 0 past the end -/
def wd (b : ByteArray) (i : Nat) : Nat := if i < b.size / 8 then le b (8 * i) 8 else 0
/-- a row record: kind, slot, rep, instance; entries (block, word, shifted, three coefficients) -/
structure GR where
  (kind slot : Nat) (rep : Bool) (I : Nat)
  e : List (Nat × Nat × Nat × List Nat)
def rowAt (b : ByteArray) (o : Nat) : GR := let q := wd b o
  ⟨q % 256, q / 256 % 256, q / 65536 % 256 > 0, q >>> 24 % 1048576, (List.range (q >>> 44)).map fun i => let k := wd b (o + 1 + 4 * i)
    (k / 65536, k % 65536 / 2, k % 2, [2, 3, 4].map fun j => wd b (o + j + 4 * i))⟩
/-- n rows from word o; stops at a row that leaves the file -/
def rowsF (b : ByteArray) : Nat → Nat → Array GR → Array GR × Nat
  | 0, o, a => (a, o)
  | n + 1, o, a => let e := o + 1 + 4 * (wd b o >>> 44); if b.size < 8 * e then (a, o) else rowsF b n e (a.push (rowAt b o))
/-- header, rows, offsets of the four dags and of the end -/
structure Xp where
  (NB NI nwd kb : Nat)
  rows : List GR
  DG : Array Nat
def parse (b : ByteArray) : Xp := let r := rowsF b (min (wd b 4) (b.size / 8)) 5 #[]
  ⟨wd b 0, min (wd b 1) 32, wd b 2, min (wd b 3) 32, r.1.toList, ((List.range 4).scanl (fun o _ => o + 1 + wd b o + 8192) r.2).toArray⟩
/-- the parse read every byte once and cut nothing -/
def exact (b : ByteArray) : Bool := let x := parse b
  x.NI = wd b 1 && x.kb = wd b 3 && x.rows.length = wd b 4 && 8 * x.DG[4]! = b.size
def GR.at (kb k sl I : Nat) (q : GR) : Lc := if q.kind = k ∧ q.slot = sl ∧ (if q.rep then I / 2 ^ kb = q.I / 2 ^ kb else I = q.I) then
  q.e.map fun x => (256 * (if x.2.2.1 = 1 then x.1 / 2 ^ kb * 2 ^ kb + I % 2 ^ kb else x.1) + 122 + x.2.1, ⟨.ofNat 64 (x.2.2.2.getD 0 0), .ofNat 64 (x.2.2.2.getD 1 0), .ofNat 64 (x.2.2.2.getD 2 0)⟩) else []
def key (kb k sl I : Nat) : Nat := 132 * (I / 2 ^ kb) + 44 * k + sl
def buckets (kb n : Nat) (l : List GR) : Array (List GR) := l.foldr (fun q a => a.modify (key kb q.kind q.slot q.I) (q :: ·)) (.replicate n [])
def look (kb : Nat) (B : Array (List GR)) (k sl I : Nat) : Lc := (B.getD (key kb k sl I) []).flatMap (·.at kb k sl I)
/-- the 16 rows of instance I: products, linear rows, sums of eight products -/
def inst (G : Nat → Nat → Nat → Lc) (I : Nat) : List Row := (List.range' 32 4).map (fun s => ⟨[(G 0 s I, G 1 s I)], G 2 s I⟩) ++ (List.range' 36 8).map (fun s => ⟨[], G 2 s I⟩) ++
  (List.range 4).map fun j => ⟨(List.range' (8 * j) 8).map fun s => (G 0 s I, G 1 s I), (List.range' (8 * j) 8).flatMap (G 2 · I)⟩
def cp (f : T → K) (l : Lc) : Lc := l.filterMap fun e => if f e.2 = 0 then none else some (e.1, kT (f e.2))
/-- component j of a product in F, as three products in K -/
def comp (j : Nat) (p : Lc × Lc) : List (Lc × Lc) := let a := cp T.c0 p.1; let b := cp T.c1 p.1; let c := cp T.c2 p.1; let d := cp T.c0 p.2; let e := cp T.c1 p.2; let f := cp T.c2 p.2
  if j = 0 then [(a, d), (b, f), (c, e)] else if j = 1 then [(a, e), (b, d ++ f), (c, e ++ f)] else [(a, f), (b, e), (c, d ++ f)]
def split (r : Row) : List Row := [⟨r.ps.flatMap (comp 0), cp T.c0 r.c⟩, ⟨r.ps.flatMap (comp 1), cp T.c1 r.c⟩, ⟨r.ps.flatMap (comp 2), cp T.c2 r.c⟩]
def triv (r : Row) : Bool := r.ps.isEmpty && r.c.isEmpty
def parts (r : Row) : List Row := let r := normR r; if triv r then [] else ((split r).map normR).filter (!triv ·)
/-- 0 = 0, then the three K-components of every row of the instances below n -/
def table (x : Xp) (n : Nat) : Array Row := let G := look x.kb (buckets x.kb (132 * n) x.rows)
  (⟨[], []⟩ :: (List.range n).flatMap fun I => (inst G I).flatMap parts).toArray
/-! Untrusted index. -/
def hLc (l : Lc) (h : UInt64) : UInt64 := l.foldl (fun h e => mixHash (mixHash h e.1.toUInt64) ⟨e.2.c0 ^^^ e.2.c1 ^^^ e.2.c2⟩) h
instance : Hashable Row := ⟨fun r => hLc r.c (r.ps.foldl (fun h p => hLc p.2 (mixHash (hLc p.1 h) 3)) 7)⟩
abbrev Idx := Std.HashMap Row Nat
def index (R : Array Row) : Idx := R.size.fold (fun i _ m => m.insertIfNew R[i] i) (.emptyWithCapacity (2 * R.size))
def Idx.find (m : Idx) (r : Row) : Nat := m.getD r 0
/-- distinct rows other than 0 = 0 -/
def Idx.count (m : Idx) : Nat := m.size - 1
end CompiledCircuits
