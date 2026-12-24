import NistP.Cores.P521AdxBase.Cases
import NistP.Word.Lanes
import NistP.Word.Embed
import NistP.Models.Link.Rule
/-!
# The table lookups of a comb with constant tables

The input is the number `K + 2 ^ digits` in words; bit `p` of the string of signs is its bit `p + 1`.
-/
namespace NistP.Cores.P521Comb
open Isa NistP.Word NistP.Sched NistP.Link

def selBits : Sel → Bits
  | .bit p => ⟨(p + 1) / 64, (p + 1) % 64, 1⟩
  | _ => default

def isBit : Sel → Bool
  | .bit _ => true
  | _ => false

def val58 : List W → Int
  | [] => 0
  | a :: r => a.toNat + 2 ^ 58 * val58 r

def canon (ws : List W) : Bool :=
  ws.length == 9 && (ws.take 8).all (·.toNat < 2 ^ 58) && (ws.getD 8 0).toNat < 2 ^ 57

/-- The words are the canonical limbs of the entry of `L` that the teeth `v` select (`n` lower ones, then the top one). -/
def isEntry (L : List (Int × Int)) (n v : Nat) (ws : List W) : Bool :=
  let s := v.testBit n
  let e := L.getD (if s then v % 2 ^ n else 2 ^ n - 1 - v % 2 ^ n) (0, 0)
  canon (ws.take 9) && canon (ws.drop 9) && val58 (ws.take 9) == e.1 &&
    val58 (ws.drop 9) == if s then e.2 else 2 ^ 521 - 1 - e.2

/-- Where a digit lies (its teeth, the top one last), and further bits on which the proof goes by cases. -/
structure Digit where
  at' : List Bits
  extra : List Bits
  deriving DecidableEq, Repr, Inhabited

def sliceStmts (f : Fn) (l : List Bits) : List Stmt := l.map fun b => .cat [⟨f.outs.getD b.i (.c 0), b.lo, b.len⟩]

/-- The named slices of the results of `f`. -/
def slices (f : Fn) (l : List Bits) : Fn :=
  ⟨f.nIn, f.body ++ sliceStmts f l, (List.range' (f.nIn + bodyWidth f.body) l.length).map .n⟩

/-- The digits hold the teeth of the table lookups. -/
def digitsOk (f : Fn) (looks : List Look) (ds : List Digit) : Bool :=
  f.wf && (slices f (ds.map (·.at'.headD default))).wf && looks.length == ds.length &&
    ds.all (fun d => d.at'.length == 1 && bitsLen d.at' < 64) &&
    match Lanes.prep (slices f (ds.map (·.at'.headD default))) with
    | some g => looks.zipIdx.all fun x => (x.1.low ++ [x.1.top]).all isBit && x.1.low.length < 63 &&
        Lanes.constLanes g ((x.1.low ++ [x.1.top]).map selBits) [x.2] fun v ws => ws == [BitVec.ofNat 64 v]
    | none => false

/-- The digits are read from the bits of the scalar. -/
def directOk (f : Fn) (looks : List Look) (ds : List Digit) : Bool :=
  f == ⟨9, [], (List.range 9).map .n⟩ && looks.zipIdx.all fun x => (x.1.low ++ [x.1.top]).all isBit &&
    (ds.getD x.2 default).at' == (x.1.low ++ [x.1.top]).map selBits

/-- Table lookup number `e` delivers the results `18 e ..`. -/
def lookOk (f : Lanes.Prep) (tables : List Table) (L : List (List (Int × Int))) (e : Nat) (l : Look) (d : Digit) : Bool :=
  let t := tables.idxOf l.tbl
  t < tables.length && l.base == [(1, 0)] && l.low.length == l.tbl.low.length && bitsLen d.at' == l.low.length + 1 &&
    Lanes.constLanes f (d.at' ++ d.extra) (List.range' (18 * e) 18) (isEntry (L.getD t []) l.low.length)

/-- The table lookups whose number is `r` modulo `m`. -/
def looksOk (f : Fn) (tables : List Table) (L : List (List (Int × Int))) (looks : List Look) (ds : List Digit)
    (m r : Nat) : Bool :=
  match Lanes.prep f with
  | some g => looks.zipIdx.all fun x => x.2 % m != r || lookOk g tables L x.2 x.1 (ds.getD x.2 default)
  | none => false

end NistP.Cores.P521Comb
