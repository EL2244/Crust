import NistP.Word.Norm
import NistP.Word.Embed
import NistP.Word.Bits
import NistP.Word.Table
import NistP.Scalar.Schedule
/-!
# Comb table lookups, case by case

A function recodes a scalar into digits, reads table entries by the digits, and adds or subtracts the limbs of
two entries as doubles.  The bits that the recoding moves are followed as sums modulo 2 of bits of the scalar.
Then, for each value of the teeth of one digit, the function is run on words of which only some bits are known;
this gives the operand of the last sum that belongs to the digit.  All operands of sums met on the way are small
integers, so that only zeros and normal doubles occur.
-/
namespace NistP.Cores.P384Avx2
open Isa Isa.Sym NistP.Word NistP.Sched

/-! ## Sums of bits modulo 2 -/

abbrev Form := Bool × List Nat

def parity (s : Nat) : List Nat → Bool
  | [] => false
  | a :: l => s.testBit a ^^ parity s l

def Form.eval (s : Nat) (f : Form) : Bool := f.1 ^^ parity s f.2

def toggle (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a = b then l else b :: toggle a l

def Form.xor (f g : Form) : Form := (f.1 ^^ g.1, f.2.foldr toggle g.2)

abbrev Forms := List (Option Form)

def bitForm (e : Trie Forms) : Option (Atom × Nat) → Option Form
  | none => some (false, [])
  | some (.c v, p) => some (v.toNat.testBit p, [])
  | some (.n i, p) => if p < 64 then ((e.get i).getD []).getD p none else none

def hasForms (e : Trie Forms) : Atom → Bool
  | .c _ => true
  | .n i => (e.get i).isSome

def formsOf (e : Trie Forms) : Stmt → Option Forms
  | .cat l => if l.all (hasForms e ·.src) then some ((List.range 64).map fun j => bitForm e (catBit l j)) else none
  | .op .xor a b _ =>
      if hasForms e a && hasForms e b then some ((List.range 64).map fun j =>
        (bitForm e (some (a, j))).bind fun f => (bitForm e (some (b, j))).map f.xor) else none
  | .op .and a (.c v) _ =>
      if hasForms e a then some ((List.range 64).map fun j =>
        if v.toNat.testBit j then bitForm e (some (a, j)) else some (false, [])) else none
  | _ => none

def formsBody : List Stmt → Nat → Trie Forms → Trie Forms
  | [], _, e => e
  | s :: r, i, e =>
    formsBody r (i + s.width) (match formsOf e s with
      | some w => e.set i w
      | none => e)

/-- The atoms hold the words of the scalar from number `j` on. -/
def formsInit : List Atom → Nat → Trie Forms
  | [], _ => .nil
  | .n i :: r, j => (formsInit r (j + 1)).set i ((List.range 64).map fun b => some (false, [64 * j + b]))
  | .c _ :: r, j => formsInit r (j + 1)

/-! ## Partly known words -/

/-- The bits outside `u` are those of `v`. -/
structure Part where
  u : W
  v : W

def Part.top : Part := ⟨-1, 0⟩

abbrev Parts := Trie Part

def Parts.atom (e : Parts) : Atom → Part
  | .c v => ⟨0, v⟩
  | .n i => (e.get i).getD .top

def catOf (f : Atom → W) : List Slice → Nat
  | [] => 0
  | s :: r => ((f s.src).toNat >>> s.lo) % 2 ^ s.len + 2 ^ s.len * catOf f r

def partOf (e : Parts) : Stmt → Part
  | .cat l => ⟨.ofNat 64 (catOf (fun a => (e.atom a).u) l), .ofNat 64 (catOf (fun a => (e.atom a).v) l)⟩
  | .sel x alts => let t := e.atom x; if t.u = 0 then e.atom (alts.getD t.v.toNat (.c 0)) else .top
  | .op o a b c =>
    let x := e.atom a; let y := e.atom b; let z := e.atom c
    if x.u = 0 ∧ y.u = 0 ∧ z.u = 0 then ⟨0, o.eval x.v y.v z.v⟩ else
    match o with
    | .xor => ⟨x.u ||| y.u, x.v ^^^ y.v⟩
    | .or => ⟨x.u ||| y.u, x.v ||| y.v⟩
    | .and => ⟨(x.u ||| y.u) &&& (x.u ||| x.v) &&& (y.u ||| y.v), x.v &&& y.v⟩
    | .mux => if x.u = 0 then (if x.v = 0 then z else y) else .top
    | _ => .top
  | _ => .top

def ofBits : List Bool → Nat
  | [] => 0
  | b :: r => b.toNat + 2 * ofBits r

/-- The bits that depend on the positions `ps` only. -/
def knownOf (ps : List Nat) (w : Forms) : W :=
  .ofNat 64 (ofBits (w.map fun | some f => f.2.all ps.contains | none => false))

def valueOf (s : Nat) (w : Forms) : W := .ofNat 64 (ofBits (w.map fun | some f => f.eval s | none => false))

inductive Item where
  | seed (i : Nat) (u : W) (w : Forms)
  | stmt (i : Nat) (s : Stmt)

def items (A : Trie Forms) (T : Trie Stmt) (ps : List Nat) (plan : List Nat) : List Item :=
  plan.filterMap fun i => match A.get i with
    | some w => some (.seed i (~~~knownOf ps w) w)
    | none => (T.get i).map (.stmt i)

def run (s : Nat) : List Item → Parts → Parts
  | [], e => e
  | .seed i u w :: r, e => run s r (e.set i ⟨u, valueOf s w⟩)
  | .stmt i t :: r, e => run s r (e.set i (partOf e t))

/-- All ways to set the bits at the given positions. -/
def casesOf : List Nat → List Nat
  | [] => [0]
  | p :: r => casesOf r ++ (casesOf r).map (· ^^^ 2 ^ p)

/-- The nodes on which the roots depend, bit by bit (a choice; nothing is proved of it). -/
def planOf (A : Trie Forms) (f : Array Stmt) (nIn : Nat) (roots : List Atom) : List Nat := Id.run do
  let n := nIn + f.size
  let all := 2 ^ 64 - 1
  let mark (m : Array Nat) (a : Atom) (k : Nat) : Array Nat := match a with
    | .n i => if k = 0 then m else m.modify i (· ||| k)
    | _ => m
  let mut m : Array Nat := roots.foldl (mark · · all) (Array.replicate n 0)
  let mut res := []
  for j in [0:n] do
    let i := n - 1 - j
    let k := m[i]!
    if k = 0 then continue
    res := i :: res
    if i < nIn || (A.get i).isSome then continue
    match f[i - nIn]! with
    | .cat l =>
      let mut k := k
      for s in l do
        m := mark m s.src ((k % 2 ^ s.len) <<< s.lo % 2 ^ 64)
        k := k >>> s.len
    | .op o a b c =>
      let w := if o == .xor || o == .or || o == .and then k else all
      m := mark (mark (mark m a w) b (if o == .mux then k else w)) c (if o == .mux then k else w)
    | .sel x alts => m := alts.foldl (mark · · k) (mark m x all)
    | _ => pure ()
  return res

/-! ## Records -/

/-- A table lookup: table, top tooth, lower teeth. -/
structure Look where
  tab : Nat
  top : Sel
  low : List Sel

def selPos : Sel → Option Nat
  | .bit p | .nbit p => some p
  | _ => none

def Look.teeth (k : Look) : List Nat := (k.top :: k.low).filterMap selPos

abbrev Tables := List (List (Nat × Nat))

/-- The point that is read; with `neg`, its negative. -/
def Look.point (k : Look) (L : Tables) (neg : Bool) (s : Nat) : Int × Int :=
  let e := (L.getD k.tab []).getD (Sched.index s (k.top.eval s) k.low) (0, 0)
  let y : Int := if k.top.eval s then e.2 else -e.2
  (e.1, if neg then -y else y)

/-- The integer that a double stands for. -/
def intOf (w : W) : Int := F64.val w / 2 ^ 1074

def small (w : W) : Bool := F64.expo w != 2047 && F64.val w % 2 ^ 1074 == 0 && (intOf w).natAbs < 2 ^ 62

def signed (neg : Bool) (x : Int) : Int := if neg then -x else x

def limbSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => limbSum f i + 2 ^ (48 * i) * f i

/-- Limbs near `10 * 2 ^ 48` of a multiple of the prime. -/
def level (i : Nat) : Int := 10 * (2 ^ 48 - 1) + (if i = 0 then 10 * 2 ^ 32 else if i = 2 then -10 * (1 + 2 ^ 32) else 0)

/-- Limbs within `2 ^ 47` of the centres that, less these, stand for the targets modulo `p`. -/
def near (p : Nat) (val : Nat → Nat → Int) (centre target : Nat → Int) : Bool :=
  allBelow (fun e => allBelow (fun i => (val e i - centre i).natAbs ≤ 2 ^ 47) 8 &&
    (limbSum (fun i => val e i - centre i) 8 - target e) % p == 0) 4

structure Ctx where
  p : Nat
  L : Tables
  A : Trie Forms
  T : Trie Stmt
  body : Array Stmt
  nIn : Nat

def Ctx.items (c : Ctx) (k : Look) (roots : List Atom) : List Item :=
  P384Avx2.items c.A c.T k.teeth (planOf c.A c.body c.nIn roots)

def Ctx.fresh (_ : Ctx) : Parts := .nil

def each {α : Type} (f : Nat → Nat → α) : List α := (List.range 32).map fun j => f (j / 8) (j % 8)

/-- The operands of operations on doubles. -/
def operands (l : List Item) : List Atom :=
  l.flatMap fun
    | .stmt _ (.op (.fma ..) a _ b) => [a, b].filter (· matches .n _)
    | _ => []

/-- The signed operands `op e i` depend on the table lookup `k` only and are near the target; the atoms listed are small integers. -/
def Ctx.side (c : Ctx) (k : Look) (neg : Bool) (op : Nat → Nat → Atom × Bool) (centre : Nat → Int)
    (target : Int × Int → Nat → Int) : Bool × List Atom :=
  let roots := each fun e i => (op e i).1
  let it := c.items k roots
  let ints := roots ++ operands it
  ((casesOf k.teeth).all fun s =>
    let r := run s it c.fresh
    ints.all (fun a => let t := r.atom a; t.u == 0 && small t.v) &&
      near c.p (fun e i => signed (op e i).2 (intOf (r.atom (op e i).1).v)) centre (target (k.point c.L neg s)), ints)

def one : W := 0x3ff0000000000000

/-- The atom is a sum or difference of doubles. -/
def Ctx.sum (c : Ctx) : Atom → Option (Atom × Atom × Bool)
  | .n o => match c.T.get o with
    | some (.op (.fma false nc) a (.c v) b) => if v = one then some (a, b, nc) else none
    | _ => none
  | .c _ => none

def targetA (a : Int × Int) (e : Nat) : Int := if e < 2 then a.1 else a.2
def targetB (b : Int × Int) (e : Nat) : Int := signed (e % 2 = 0) (targetA b e)

/-- The limbs `out e i` are a record of the points of two table lookups. -/
def Ctx.record (c : Ctx) (a b : Look) (neg : Bool) (out : Nat → Nat → Atom) : Bool × List Atom :=
  let ops := (each fun e i => (c.sum (out e i)).getD (.c 0, .c 0, false)).toArray
  let r := run 0 (c.items a (ops.toList.flatMap fun o => [o.1, o.2.1])) c.fresh
  let sw := ops.map fun o => (r.atom o.1).u != 0
  let op (side : Bool) (e i : Nat) : Atom × Bool :=
    let o := ops.getD (8 * e + i) (.c 0, .c 0, false)
    if sw.getD (8 * e + i) false = side then (o.1, false) else o.2
  let x := c.side a neg (op false) level targetA
  let y := c.side b neg (op true) (fun _ => 0) targetB
  (allBelow (fun e => allBelow (fun i => c.sum (out e i) == ops[8 * e + i]?) 8) 4 && x.1 && y.1, x.2 ++ y.2)

def listed (S : Trie Unit) : Atom → Bool
  | .c v => small v
  | .n i => (S.get i).isSome

/-- The atom is the condition of a sum or difference of small integers. -/
def Ctx.holds (c : Ctx) (S : Trie Unit) : Atom → Bool
  | .n o => match c.T.get o with
    | some (.op (.fmaOk ..) a (.c v) b) => v == one && listed S a && listed S b
    | _ => false
  | .c v => v != 0

/-- Sums in `f` that have the values of the first six results of `g` at one input (a choice). -/
def findWords (f g : Fn) : List Atom :=
  let x : List W := (List.range f.nIn).map fun i => .ofNat 64 (0x9e3779b97f4a7c15 * (i + 1) ^ 3)
  let h : Fn := ⟨f.nIn, f.body.take 200, []⟩
  let σ := h.nodes (fun _ _ => []) x
  ((g.eval ⟨fun _ _ => [], fun _ _ => True⟩ x).take 6).map fun w =>
    match (List.range (f.nIn + 200)).find? fun i => σ i == w && (h.body[i - f.nIn]? matches some (.op .add ..) | some (.op .adc ..)) && f.nIn ≤ i with
    | some i => .n i
    | none => .c 0

/-- Number of the result that holds limb `i` of element `e` of record `r` in lane `l`. -/
def slot (r l e i : Nat) : Nat := 32 * (4 * r + e) + 4 * i + l

/-- `f` gives `n` records for the scalar that `g` computes, then words that are not zero. -/
def checkFlat (p : Nat) (L : Tables) (f g : Fn) (n : Nat) (looks : Nat → Nat → Look × Look × Bool) : Bool :=
  let src := findWords f g
  let outs := f.outs.toArray
  let c : Ctx := ⟨p, L, formsBody f.body f.nIn (formsInit src 0), index f.body f.nIn .nil, f.body.toArray, f.nIn⟩
  let rs := (List.range (4 * n)).map fun j =>
    let k := looks (j / 4) (j % 4)
    c.record k.1 k.2.1 k.2.2 fun e i => outs.getD (slot (j / 4) (j % 4) e i) (.c 0)
  wfBody f.nIn f.body && src.length == 6 && sameFn .nil 0 ⟨f.nIn, f.body, src⟩ g && limbSum level 8 % p == 0 &&
    rs.all (·.1) && (f.outs.drop (128 * n)).all (c.holds (markAtoms .nil (rs.flatMap (·.2))))

/-- The function whose results are the assumptions of `f`. -/
def conditions (f : Fn) : Fn := ⟨f.nIn, f.body, f.body.filterMap fun | .assert a => some a | _ => none⟩

/-- `f` with more results: the `k` results of function `id` at the arguments of each call. -/
def withCalls (f : Fn) (id k : Nat) : Fn :=
  let cs := f.body.filterMap fun | .app _ args _ => some (Stmt.app id args k) | _ => none
  ⟨f.nIn, f.body ++ cs, f.outs ++ (List.range (bodyWidth cs)).map fun j => .n (f.nIn + bodyWidth f.body + j)⟩

/-- `f` calls function number `id` only, which is `callee`; it gives the records, and the assumptions of the calls hold. -/
def checkFront (p : Nat) (L : Tables) (f : Fn) (id : Nat) (callee g : Fn) (n : Nat)
    (looks : Nat → Nat → Look × Look × Bool) : Bool :=
  let c := conditions callee
  let h := withCalls f (id + 1) c.outs.length
  let w := f.nIn + bodyWidth f.body
  f.body.all (fun | .app j args _ => j == id && args.all (·.lt w) | .assert _ => false | _ => true) &&
    f.outs.all (·.lt w) && f.outs.length == 128 * n && wfBody h.nIn h.body && callsBelow 0 callee.body &&
    callsBelow 0 g.body &&
    match flatten ((Trie.nil.set id callee).set (id + 1) c) 1 h with
    | some u => checkFlat p L u g n looks
    | none => false

end NistP.Cores.P384Avx2
