import Std.Data.HashMap
import Std.Data.HashSet
import NistP.Small.Check.Net
import NistP.SmallBase.Check.ChainSteps
/-!
# Programs of the machine (machine.h), and what a run is given and asked for

tapeFn is the definition of the machine: a function on words whose calls mean the lanes that it lists.
-/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace

def slot (i : Nat) : Nat := 10 * i
/-- The slot of T0; T1 to T3 and the four of INVERT follow. -/
def t0 := 17
def digitsAt := 250
def scratchAt := 304
def fieldAt := 504
def memoryWords := 7704
def number9 (a : Nat) : List Nat := List.range' a 9

/-- Limb k of the element at word a is word a + k·step (in twelve words for nine limbs, a + 4·(k mod 3) + k/3), and the next element begins unit words on. -/
structure Form where
  bits : Nat
  limbs : Nat
  step : Nat
  unit : Nat
  entry : Nat
  least : Nat
  fresh : Bool := false      -- tables hold elements as products leave them, which LESS counts on
  deriving Repr, Inhabited

def Form.cells (F : Form) (a : Nat) : List Nat := (List.range F.limbs).map fun j => if F.limbs < F.unit then a + 4 * (j % 3) + j / 3 else a + j * F.step
def Form.element (F : Form) (i : Nat) : List Nat := F.cells (fieldAt + i * F.unit)
/-- The words of half h of a secret table at a; with planes, the halves take turns in groups of least entries. -/
def Form.half (F : Form) (a size h : Nat) : List Nat :=
  if F.step = 1 then List.range' (a + h * F.limbs * size) (F.limbs * size)
  else (List.range (size / F.least)).flatMap fun g => List.range' (a + (2 * g + h) * F.least * F.limbs) (F.least * F.limbs)
/-- The class of what table is given: with planes it copies limbs, and all instructions carry. -/
def Form.entryClass (F : Form) : Nat := if F.step = 1 ∧ !F.fresh then 7 else 0
def Form.size (F : Form) : Nat := (F.bits + 7) / 8

/-- Inputs: the cells memIn, the tables, the cells of in0 and of in1.  Results: the status, the cells of out, the cells memOut. -/
structure Run where
  prog : List Nat
  consts : List (Nat × Nat)
  memIn : List Nat := []
  tables : Nat := 0
  in0 : Nat := 0
  in1 : Nat := 0
  out : Nat := 0
  memOut : List Nat := []
  given : List Given := []
  want : List Arg := []
  secret : Bool := false
  keeps : List Nat := []      -- cells that later runs need, beside the constants
  deriving Repr, Inhabited

def cellsOf (bytes : Nat) : Nat := (bytes + 7) / 8
def Run.tableAt (r : Run) : Nat := r.memIn.length
def Run.in0At (r : Run) : Nat := r.tableAt + r.tables
def Run.in1At (r : Run) : Nat := r.in0At + cellsOf r.in0
def Run.nArg (r : Run) : Nat := r.in1At + cellsOf r.in1

structure Ins where
  code : Nat
  n : Nat
  d : Nat
  a : Nat
  b : Nat
  more : Nat := 0
  deriving Repr, Inhabited

def decode (w : Nat) : Ins := ⟨w % 256, w / 2 ^ 8 % 256, w / 2 ^ 16 % 65536, w / 2 ^ 32 % 65536, w / 2 ^ 48 % 65536, 0⟩

def decodeAll : List Nat → List Ins
  | w :: v :: r => if w % 256 = 18 ∨ w % 256 = 23 ∨ w % 256 = 24 then { decode w with more := v } :: decodeAll r else decode w :: decodeAll (v :: r)
  | l => l.map decode

/-- Rounds of four products (gen/rounds.go): result j of round i is element 4i + j from d on.  A factor is a sum of such
elements, by their numbers, and of elements other than these (from 100 on); without a second factor a result is the sum.  Sums are made beyond the memory. -/
def rounds (u d : Nat) (other : List Nat) (l : List (List (List Int × List Int))) : List Ins :=
  let place (t : Int) := if t.natAbs < 100 then d + u * (t.natAbs - 1) else other.getD (t.natAbs - 100) 0
  let total (a : Nat) (f : List Int) : List Ins := ⟨16, 1, a, place (f.headD 0), 0, 0⟩ :: f.tail.map fun t => ⟨if t < 0 then 15 else 14, 1, a, a, place t, 0⟩
  l.zipIdx.flatMap fun r =>
    let lanes := r.1.zipIdx.filter (·.1.1 ≠ [])
    lanes.flatMap (fun x => total (30000 + u * x.2) x.1.1 ++ if x.1.2 = [] then [] else total (30000 + u * (4 + x.2)) x.1.2) ++
      lanes.map fun x => ⟨if x.1.2 = [] then 16 else 11, 1, d + u * (4 * r.2 + x.2), 30000 + u * x.2, 30000 + u * (4 + x.2), 0⟩

/-- Numbers count from 1. -/
def twice (u d : Nat) : List Ins := rounds u d [] [[([8, -5, -7], [8, -5, -7]), ([8, -5, -7], [5]), ([8, -5], [8, -5]), ([7], [7])],
  [([2], [1]), ([2, -3], [6]), ([2, -3], [2, -3]), ([2, -3], [4])]]

/-- One turn of STEP for column j (step-5r4): F², F³, X, w and b are elements 15 to 19 from d on. -/
def turn (u d a b j : Nat) : List Ins :=
  let (z, e, X, w, B) := (d + 15 * u, d + 16 * u, d + 17 * u, d + 18 * u, d + 19 * u)
  let (r, i, n, h, E, t, c, H, k, EE, f) := (d, d + u, d + 2 * u, d + 3 * u, d + 4 * u, d + 5 * u, d + 6 * u, d + 7 * u, d + 8 * u, d + 9 * u, d + 10 * u)
  let (x, v, y, m) := (a + u * j, a + u * j - u, b + u * j, b + u * j + u)
  let op (code d a b : Nat) : Ins := ⟨code, 1, d, a, b, 0⟩
  let (mul, add, sub) := (op 11, op 14, op 15)
  [sub h B X, add H B X, add H H X, mul r y e, mul i h h, add i i i, mul n m e, sub n w n, sub r r n, mul E r r, mul t i H, sub E E t, sub E E t,
    mul c n h, add c c c, mul k E r, mul EE E E, mul f c i, add k k f, add f f k, add k k k, mul t k c, mul f f n, add f f f, mul z z EE, mul E EE E,
    mul e e E, mul X x z, add X X t, add w f EE, mul w w k, mul B v z]

/-- CHORD and CHORDBY: t = W·(x1 + x2) in the place of x2, X = m² − t, C·(n1 + n2) in the place of n2, N = m·(2X − t) − C·(n1 + n2). -/
def chord (i : Ins) : List Ins :=
  let (n1, x2, n2, C) := (i.more % 65536, i.more / 2 ^ 16 % 65536, i.more / 2 ^ 32 % 65536, i.more / 2 ^ 48)
  let op (code d a b : Nat) : Ins := ⟨code, i.n, d, a, b, 0⟩
  let (by', s) := (if i.code = 23 then 11 else 12, 30000)
  [op 14 s i.d x2, op by' x2 s i.b, op 13 s i.a 0, op 15 i.d s x2, op 14 s n1 n2, op by' n2 s C, op 14 s i.d i.d, op 15 s s x2, op 11 s i.a s, op 15 n1 s n2]

/-- TEETH and LADDER (gen/rows521.go): X, N, Z and F are elements 0 to 3 from d on, U and V follow, and the rest is scratch. -/
def tangent (u : Nat) (i : Ins) : List Ins :=
  let e (k : Nat) := i.d + u * k
  let (X, N, Z, F, U, V) := (e 0, e 1, e 2, e 3, e 4, e 5)
  let op (code d a b : Nat) : Ins := ⟨code, 1, d, a, b, 0⟩
  let (mul, add, sub) := (op 11, op 14, op 15)
  let (g, L, b, D) := (e 6, e 7, e 8, e 9)
  let flip := [mul g N N, mul L U V, sub L L F, add L L g, mul b g X, mul D L L, sub D D b, sub D D b, sub D D b, mul F L D, mul Z N Z, add X D b,
    mul N g g, add N N F, add N N F, add U D N, add V D L, sub V V N]
  let (h, r, J, W, E) := (e 6, e 7, e 8, e 9, e 10)
  let touch (x n : Nat) := [mul E Z Z, mul h x E, sub h h X, mul r n Z, mul r r E, sub r r N, mul E h h, add E E E, add E E E, mul J E h, mul W E X, mul E r r, sub E E J,
    sub E E W, sub E E W, sub E E W, sub F J r, mul F E F, add N N E, mul N J N, sub N N F, add N N N, add X E W, sub W Z h, mul W W W, mul Z Z Z, sub Z W Z, mul h h h, sub Z Z h, sub U E N, sub V E r, add V V N]
  [add U X X, add U U X, op 16 V X 0] ++ (List.range i.n).flatMap (fun j =>
    if i.code = 25 then flip ++ [⟨16, 3, i.a + 4 * u * j, X, 0, 0⟩, ⟨99, 1, i.a + u * (4 * j + 3), 0, 0, 0⟩] else (List.replicate 6 flip).flatten ++ touch (i.a + u * (i.n - 1 - j)) (i.b + u * (i.n - 1 - j))) ++
    [if i.code = 25 then ⟨99, 160, X, 0, 0, 0⟩ else ⟨99, 157, F, 0, 0, 0⟩]

/-- The instructions in the order in which they run. -/
def unroll (u : Nat) : Nat → List Ins → List Ins
  | fuel + 1, i :: r =>
    if i.code = 19 then
      let body := r.takeWhile (·.code ≠ 20)
      (List.range i.n).reverse.flatMap (fun t => body.map fun j => if j.code = 17 then { j with a := j.a + j.b * t } else j) ++
        unroll u fuel (r.drop (body.length + 1))
    else if i.code = 21 then (List.replicate i.n (twice u i.d)).flatten ++ unroll u fuel r
    else if i.code = 22 then (List.range i.n).reverse.flatMap (turn u i.d i.a i.b) ++ unroll u fuel r
    else if i.code = 23 ∨ i.code = 24 then chord i ++ unroll u fuel r
    else if i.code = 25 ∨ i.code = 27 then tangent u i ++ unroll u fuel r
    else if 28 ≤ i.code ∧ i.code ≤ 30 then { i with code := if i.code = 28 then 14 else 15 } :: unroll u fuel r      -- PLUS, MINUS and LESS
    else i :: unroll u fuel r
  | _, _ => []

structure Tape where
  mem : Array Node
  digit : Array Node
  out : Array Node      -- bytes
  ok : Node
  status : Node
  body : Array Isa.Stmt
  next : Nat
  means : Array (List Lane)
  index : Std.HashMap (List Nat) Nat
  more : Array Node := #[]
  dirty : Array Bool := .replicate memoryWords false
  src : Option (Nat × Nat) := none      -- other places for in0 and in1
  tabs : Option (Array Node) := none      -- other words for the tables
  deriving Inhabited

namespace Tape
variable (s : Tape)

def read (l : List Nat) : List Node := l.map (s.mem.getD · (.c 0))
def write (l : List Nat) (v : List Node) : Tape := 
  { s with mem := (l.zip v).foldl (fun m x => m.setIfInBounds x.1 x.2) s.mem, dirty := l.foldl (·.setIfInBounds · true) s.dirty }

def call (key : List Nat) (lanes : Unit → List Lane) (args : List Node) (k : Nat) : Tape × List Node :=
  let (f, s) := match s.index[key]? with
    | some f => (f, s)
    | none => (s.means.size, { s with index := s.index.insert key s.means.size, means := s.means.push (lanes ()) })
  ({ s with body := s.body.push (.app f args k), next := s.next + k }, (List.range' s.next k).map .n)

def into (d : List Nat) (key : List Nat) (lanes : Unit → List Lane) (args : List Node) : Tape :=
  let r := s.call key lanes args d.length
  r.1.write d r.2

def pack (width : Nat) (l : List Node) : Tape × Node :=
  ({ s with body := s.body.push (.cat (l.map (⟨·, 0, width⟩))), next := s.next + 1 }, .n s.next)

def lane (name : String) (ins : List Arg) (outs : List Out) : Lane := { name, ins, outs }
def num (i : Nat) : Arg := .data 0 (number9 (9 * i))
def numbers (name : String) (k : Nat) : List Lane := [lane name ((List.range k).map num) [.data 0 (number9 0) 0]]
def binary (L : Nat) (e : Expr) (l : List (Nat × Nat × Nat)) : List Lane :=
  l.map fun c => lane "" [.elem c.1 (List.range L), .elem c.2.1 (List.range' L L)] [.elem c.2.2 (List.range L) e]
def sums : List (Nat × Nat × Nat) := (List.range' 1 6).flatMap fun a => (List.range' 1 (7 - a)).map fun b => (a, b, a + b)

def step (F : Form) (r : Run) (junk : Node) (i : Ins) : Tape :=
  let L := F.limbs
  let each (f : Tape → Nat → Tape) := (List.range i.n).foldl f s
  let el (a j : Nat) := F.cells (a + j * F.unit)
  let two (e : Expr) (l : List (Nat × Nat × Nat)) (b : Nat → List Nat) :=
    let args := (List.range i.n).map fun j => s.read (el i.a j) ++ s.read (b j)
    each fun t j => t.into (el i.d j) [i.code] (fun _ => binary L e (if F.step = 1 then l else [(7, 7, 0)])) (args.getD j [])
  match i.code with
  | 0 =>
    let (t, v) := s.call [0] (fun _ => [lane "status" [.data 0 [0]] [.data 0 [0] 0]]) [s.ok] 1
    let t := { t with status := v.headD junk, ok := .c (-1) }
    if i.n ≠ 0 then { t.write (List.range fieldAt) (.replicate fieldAt (.c 0)) with digit := .replicate 256 (.c 0) } else t
  | 1 =>
    let (t, v) := s.call [1] (fun _ => [lane "check" [.data 0 [18], num 0, num 1] [.data 0 [0] 0]]) (s.read (number9 i.a) ++ s.read (number9 i.b) ++ [s.ok]) 1
    { t with ok := v.headD junk }
  | 2 => s.into (number9 i.d) [2, i.n, i.b % 8] (fun _ => [lane "load" ((List.range' (i.b % 8) i.n).map fun j => .bits (j / 8) (8 * (j % 8)) 8) [.data 0 (number9 0) 0]])
      ((List.range' ((if i.a = 0 then (s.src.getD (r.in0At, r.in1At)).1 else (s.src.getD (r.in0At, r.in1At)).2) + i.b / 8) (cellsOf (i.b % 8 + i.n))).map .n)
  | 3 =>
    let (t, v) := s.call [3, i.n] (fun _ => [lane "store" [.data 0 [9], num 0, .const i.n] ((List.range i.n).map fun j => .fields j [(8, j)])])
      (s.read (number9 i.a) ++ [s.ok]) i.n
    { t with out := v.zipIdx.foldl (fun o x => o.setIfInBounds (i.d + x.2) x.1) t.out }
  | 4 => s.into (number9 i.d) [4] (fun _ => numbers "add" 2) (s.read (number9 i.a ++ number9 i.b))
  | 5 => s.into (number9 i.d) [5] (fun _ => numbers "reduce" 2) (s.read (number9 i.b ++ number9 i.a))
  | 6 => s.into (number9 i.d) [6, i.n] (fun _ => numbers "mul" 3) (s.read (number9 i.b ++ number9 i.d ++ number9 i.a))
  | 7 => (s.write (List.range' (slot (t0 + 4)) 40) (.replicate 40 junk)).into (number9 (i.d % 2048)) [7, i.n, i.d / 2048] (fun _ => numbers "inverse" 2)
      (s.read (number9 i.b ++ number9 i.a))
  | 8 =>
    let k := if i.n = 1 then i.b / 256 / 64 + 1 else 9      -- for one column the words that hold its places
    let (t, v) := s.call [8, i.n, i.b, k] (fun _ => [lane "digits" [.const i.n, .const (i.b % 256), .const (i.b / 256), .data 0 (List.range k)]
      ((List.range i.n).map fun j => .fields j [(15, j), (1, i.n)])]) (s.read (List.range' i.a k)) i.n
    { t with digit := v.zipIdx.foldl (fun o x => o.setIfInBounds (i.d + x.2) x.1) t.digit }
  | 9 => s.into (el i.d 0) [9] (fun _ => [lane "set" [num 0] [.elem 0 (List.range L) (.cast 0)]]) (s.read (number9 i.a))
  | 10 => s.into (number9 i.d) [10] (fun _ => [lane "id" [.elem 7 (List.range L)] [.data 0 (number9 0) 0]]) (s.read (el i.a 0))
  | 11 => two (.mul (.var 0) (.var 1)) [(7, 7, 1)] (el i.b)
  | 12 => two (.mul (.var 0) (.var 1)) [(7, 7, 1)] fun _ => el i.b 0
  | 13 => two (.mul (.var 0) (.var 1)) [(7, 7, 1)] (el i.a)
  | 14 | 28 => two (.add (.var 0) (.var 1)) sums (el i.b)
  | 15 | 29 | 30 => two (.sub (.var 0) (.var 1)) [(7, 7, 1)] (el i.b)
  | 16 => each fun t j => t.write (el i.d j) (s.read (el i.a j))
  | 17 => each fun t j => t.write (el i.d j) (s.read (el i.a 0))
  | 18 =>
    let size := i.more / 2 ^ 32
    let half (name : String) (h : Nat) (t : Tape) (d j : Nat) :=
      t.into (el d j) [18, h, size] (fun _ => [lane name [.data size (List.range (L * size)), .bits (L * size) 0 15] [.elem 1 (List.range L) (.cast 0)]])
        ((F.half (i.more % 2 ^ 32) size h).map (fun k => (s.tabs.map (·.getD k junk)).getD (.n (r.tableAt + k))) ++ [s.digit.getD (i.b + j) junk])
    each fun t j => half "scan.n" 1 (half "scan.x" 0 t i.d j) i.a j
  | 31 | 32 =>
    let k := if i.code = 31 then 1 else 4
    (s.write (List.range' scratchAt 200) (.replicate 200 junk)).into ([0, 10, 20].flatMap fun j => number9 (i.d + j)) [i.code, i.n]
      (fun _ => [lane ((if i.n = 6 then "open " else "") ++ if k = 1 then "base" else "times") (.data 0 [9 * k] :: (List.range k).map num) ([0, 1, 2].map fun j => .data 0 (number9 (9 * j)) j)])
      (s.read (number9 i.a ++ ([0, 10, 20].take (k - 1)).flatMap fun j => number9 (i.b + j)) ++ [s.ok])
  | 33 => s.into (number9 i.d) [33] (fun _ => numbers "divide" 2) (s.read (number9 i.a ++ number9 i.b))
  | 34 => s.into (number9 i.d ++ number9 (i.d + 10)) [34] (fun _ => [lane "pair" [num 0, num 1, num 2] [.data 0 (number9 0) 0, .data 0 (number9 9) 1]]) (s.read (number9 i.a ++ number9 i.b ++ number9 (i.b + 10)))
  | 35 => s
  | 26 =>
    let (t, v) := s.call [26, i.n] (fun _ => [lane "windows" [.const i.n, num 0] ((List.range i.n).map fun j => .fields j [(15, j), (1, i.n)])]) (s.read (number9 i.a)) i.n
    { t with digit := v.zipIdx.foldl (fun o x => o.setIfInBounds x.2 x.1) t.digit }
  | 99 => each fun t j => t.write (el i.d j) (.replicate L junk)      -- scratch
  | _ => { s with ok := junk, mem := .replicate 60000 junk }

def run (F : Form) (r : Run) (junk : Node) (prog : List Nat) : Tape := (unroll F.unit prog.length (decodeAll prog)).foldl (fun t i => t.step F r junk i) s

def start (r : Run) : Tape :=
  let junk := Isa.Atom.n r.nArg
  let t : Tape := ⟨.replicate 60000 junk, .replicate 256 junk, .replicate r.out junk, .c (-1), junk, #[], r.nArg + 1, #[], {}, #[], #[], none, none⟩
  { (t.write (r.consts.map (·.1)) (r.consts.map fun x => .c (.ofNat 64 x.2))).write r.memIn ((List.range r.memIn.length).map .n) with
    dirty := .replicate memoryWords false }

def finish (r : Run) : Isa.Fn × Array (List Lane) :=
  let add (width : Nat) (a : Array Node) (t : Tape × List Node) (k : Nat) :=
    let x := t.1.pack width (a.toList.drop (k * (64 / width)) |>.take (64 / width))
    (x.1, t.2 ++ [x.2])
  let (t, o) := (List.range (cellsOf r.out)).foldl (add 8 s.out) (s, [])
  let (t, m) := r.memOut.foldl (fun t k => if digitsAt ≤ k ∧ k < scratchAt then add 16 s.digit t (k - digitsAt) else (t.1, t.2 ++ s.read [k])) (t, [])
  (⟨r.nArg + 1, t.body.toList, s.status :: o ++ m ++ s.more.toList⟩, t.means)
end Tape

/-- The program calls routines, or clears behind them. -/
def Run.asksChoice (r : Run) : Bool := (decodeAll r.prog).any fun i => 31 ≤ i.code || i.code == 0 && 2 ≤ i.n

/-- One more input than the run names stands for all that is not known. -/
def tapeFn (F : Form) (r : Run) : Isa.Fn × Array (List Lane) := ((Tape.start r).run F r (.n r.nArg) r.prog).finish r

/-! ## What fastp_init and the comb writers make -/

deriving instance Inhabited for Shape

structure Comb where
  shape : Shape
  offset : Nat      -- its slot
  at' : List Nat
  deriving Repr, Inhabited

/-- A run, or a call of table (x, n, count, offset of the table, first, size, secret). -/
inductive Event where
  | run (prog : List Nat) | table (args : List Nat)
  deriving Repr, Inhabited

structure Dump where
  form : Form := default
  narrow : Nat := 1      -- the class of the state in the slope plane
  zeros : Nat := 0        -- the class of the element zero; on AArch64 it consists of zeros, which MINUS counts on
  made : Nat := 0
  windows : Nat := 0      -- of a point seen once, if it goes by windows
  top : Bool := false      -- the sum of two public combs begins at the top column
  b : Nat := 0
  constants : List Nat := []
  combs : List Comb := []
  programs : List (List Nat) := []
  writers : List (List Event) := []
  choice : Nat := 0      -- the word CHOICE: its bytes 2 and 3 name routines for BASE and TIMES, byte 6 those for public numbers alone
  more : List (Nat × List Nat) := []      -- what fastp_extend writes behind the stamp: runs of words from a place on,
  halves : List (Nat × Nat) := []      -- and single halves of words
  stride : Nat := 0      -- the length of each of the digests of sign8
  extras : List (List Nat) := []      -- what fastp_extend writes
  method : Nat := 0      -- of ECDH, for fastp_init_with
  extra : List Nat := []      -- its three numbers
  deriving Repr, Inhabited

def hex (s : String) : Nat := s.toList.foldl (fun a c => 16 * a + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

def Dump.line (D : Dump) (words : List String) : Dump :=
    match words with
    | w :: r =>
      let last (e : Event) := { D with writers := D.writers.dropLast ++ [D.writers.getLastD [] ++ [e]] }
      match w, r.map hex with
      | "form", [a, b, c, d, e, f] => { D with form := ⟨a, b, c, d, e, f, (a, b, c) == (384, 8, 1)⟩, narrow := if (a, b, c) = (384, 8, 1) then 8 else if c = 1 then 1 else 0, zeros := if (c, f) = (1, 8) then 5 else 0 }
      | "made", [a] => { D with made := a }
      | "windows", [a] => { D with windows := a }
      | "b", l => { D with b := l.foldr (· + 2 ^ 64 * ·) 0 }
      | "constants", l => { D with constants := l, choice := l.getD 169 0 }
      | "shape", a :: b :: c :: j :: s :: d :: l => { D with combs := D.combs ++ [⟨⟨a, b, c, j, s⟩, d, l⟩] }
      | "method", a :: l => { D with method := a, extra := l }
      | "top", [a] => { D with top := a != 0 }
      | "program", l => { D with programs := D.programs ++ [l] }
      | "more", a :: l => { D with more := D.more ++ [(a, l)] }
      | "half", [a, b] => { D with halves := D.halves ++ [(a, b)] }
      | "extra", l => { D with extras := D.extras ++ [l] }
      | "comb", _ => { D with writers := D.writers ++ [[]] }
      | "run", l => last (.run l)
      | "table", l => last (.table l)
      | _, _ => D
    | _ => D
def Dump.parse (text : String) : Dump := (text.splitOn "\n").foldl (init := {}) fun D l => D.line (l.splitOn " ")

/-- Run i is the piece of `bases` for this count and point. -/
def pieceOf (i : Nat) : Nat × Nat := if i < 29 then (2, i - 27) else if i < 32 then (3, i - 29) else (6, i - 32)

namespace Dump
variable (D : Dump)

def chain : Chain := Chain.all.getD (D.method - 1) default
/-- With the method of E: its program for ECDH, its writer, and its tables as comb 4 -/
def under (E : Dump) : Dump :=
  let g := E.chain.tables
  { D with method := E.method, extra := E.extra, programs := D.programs.set 1 (E.programs.headD []), writers := D.writers.set 2 (E.writers.headD []),
           combs := D.combs ++ [⟨⟨1, g * E.chain.teeth, g, 0, 0⟩, 0, (List.range (g + 1)).map (· * (32 / g * D.form.entry))⟩] }
/-- T1, SQUARE and ONES -/
def copied : List (Nat × Nat) := D.extra.zipIdx.map fun x => (slot ([18, 23, 24].getD (x.2 / 9) 0) + x.2 % 9, x.1)
def tabling : List Nat := (((D.writers.getD 2 []).filterMap fun | .run p => some p | _ => none).getD 1 [])
def tabled : Nat := ((D.writers.getD 2 []).findSome? fun | .table (a :: _) => some a | _ => none).getD 0

/-- The run calls the routines for public numbers (byte 6 of CHOICE): it runs on fastp_run_open384. -/
def _root_.NistP.Small.Run.opens (r : Run) : Bool := r.prog.any (· % 65536 == 31 + 256 * 6)
/-- ECDH by TIMES ends in DIVIDE. -/
def divides : Bool := (D.programs.getD 19 []).any (· % 256 == 33)
def has (byte : Nat) : Bool := D.choice / 256 ^ byte % 256 != 0
/-- BASE serves verification too. -/
def sums : Bool := D.has 2 && !(D.divides && D.form.bits == 521)
/-- The words of its own text that BASE loads from the place of tables -/
def ahead : Nat := if D.has 2 then D.choice / 2 ^ 56 * 128 else 0
def comb (i : Nat) : Comb := D.combs.getD i default
def constant (i : Nat) : Nat := ((D.constants.drop (slot i)).take 9).foldr (· + 2 ^ 64 * ·) 0

/-- Inputs 0 and 1 are the bytes of in0 and in1. -/
def bytesGiven (pos h n : Nat) : List Given := (List.range (cellsOf n)).map fun k => .bytes (pos + k) h (8 * k) (min 8 (n - 8 * k))
/-- Inputs 100 + 2m and 101 + 2m are the halves of table m.  Behind the tables of a comb that is kept lies one for the start. -/
def tablesGiven (pos : Nat) (c : Comb) : List Given := (List.range (c.at'.length - 1)).flatMap fun m =>
  let words := (c.at'.getD (m + 1) 0 - c.at'.getD m 0) / 2
  [0, 1].map fun h => .data (words / D.form.limbs) (D.form.half (pos + c.at'.getD m 0) (words / D.form.limbs) h) (100 + 2 * m + h)

/-- What lies in memory before or after a run: a number in a slot (input 10 + i for Ti, 16 + j for a coordinate of the point, 44 + j from WORK on), an element of a weight (input h), one with a fixed residue, digits (15 bits in 16). -/
inductive Item where
  | number (i : Nat) | element (i weight h : Nat) | fixed (i n : Nat) | digits (n : Nat) | point (j : Nat) | work (j : Nat)

def cells : Item → List Nat
  | .number i => number9 (slot (t0 + i))
  | .element i _ _ | .fixed i _ => D.form.element i
  | .digits n => List.range' digitsAt ((n + 3) / 4)
  | .point j => number9 (slot (25 + j))
  | .work j => number9 (slot (21 + j))

def places (pos : Nat) : List Item → List (Item × List Nat)
  | [] => []
  | x :: r => (x, List.range' pos (D.cells x).length) :: places (pos + (D.cells x).length) r

/-- The number of program i in curve.c -/
def cNumber (i : Nat) : Nat := [0, 1, 3, 4, 5, 6, 9, 11, 12, 13, 14, 10, 2, 7, 8, 15, 16].getD i 99

/-- Key, ECDH and signing are the programs by routines if CHOICE names these. -/
def place (i : Nat) : Nat := if i = 0 ∧ D.has 2 then 18 else if i = 1 ∧ D.has 3 then 19 else if i = 2 ∧ D.has 2 then 20 else if i = 18 then (if D.has 6 then 21 else 17) else cNumber i
def make (i : Nat) (before after : List Item) (comb : Option Nat) (in0 in1 out : Nat) (secret : Bool) : Run :=
  let r : Run := { prog := if i < 20 then D.programs.getD (D.place i) [] else if i < 27 then D.extras.getD ([0, 5, 6, 1, 2, 3, 4].getD (i - 20) 0) [] else D.extras.getD (i - 4) [], consts := D.constants.zipIdx.map (·.swap), memIn := before.flatMap D.cells, memOut := after.flatMap D.cells,
                   tables := (comb.map fun c => (D.comb c).at'.getLastD 0).getD (if i ∈ [0, 2, 15] then D.ahead else 0), in0, in1, out, secret }
  { r with
    given := (D.places 0 before).flatMap (fun
        | (.number i, l) => [.data 0 l (10 + i)] | (.point j, l) => [.data 0 l (16 + j)] | (.work j, l) => [.data 0 l (44 + j)] | (.element _ w h, l) => [.elem w l h] | (.fixed _ n, l) => [.num (if n = 0 then D.zeros else 0) l n] | _ => []) ++
      (comb.map fun c => D.tablesGiven r.tableAt (D.comb c)).getD [] ++ bytesGiven r.in0At 0 in0 ++ bytesGiven r.in1At 1 in1
    want := .data 0 [0] :: (List.range out).map (fun j => .bits (1 + j / 8) (8 * (j % 8)) 8) ++
      (D.places (1 + cellsOf out) after).flatMap fun
        | (.number _, l) | (.point _, l) | (.work _, l) => [.data 0 l] | (.element _ w _, l) => [.elem w l] | (.fixed _ n, l) => [.elem (if n = 0 then D.zeros else 0) l]
        | (.digits n, l) => (List.range n).map fun j => .bits (l.getD (j / 4) 0) (16 * (j % 4)) 15 }

def both : List Item := [.fixed 0 0, .fixed 1 1]
/-- X, N, F² and F³ -/
def result : List Item := [.element 2 2 20, .element 3 1 21, .element 4 1 22, .element 5 1 23]
/-- The start of the comb of a point seen once, and its F² and F³ -/
def scale : List Item := [.element 12 1 26, .element 13 1 27, .element 10 1 24, .element 11 1 25]
/-- σ, η, t and H, or by windows x, 2y and their squares -/
def plane : List Item := if D.windows ≠ 0 then [.element 2 0 40, .element 3 0 41, .element 6 0 42, .element 7 0 43] else [.element 20 D.narrow 40, .element 21 D.narrow 41, .element 22 D.narrow 42, .element 23 D.narrow 43]
/-- The points of a public comb -/
def points : Nat := (D.comb 0).shape.columns * (D.comb 0).shape.count
/-- What pick writes: n points, x as in the tables, and the start at element a -/
def picked (n : Nat) : List Item := (List.range (2 * n)).map fun i => .element (16 + i) (if i < n then 0 else 1) (1000 + i)
def begun (a : Nat) : List Item := [.element a 1 30, .element (a + 1) 1 31]

/-- Eight digests modulo n -/
def digested : List Item := (List.range 8).map fun i => .element (568 + i) 0 (50 + i)

/-- By windows, ONCE_BOTH makes a quarter of T1 in T3. -/
def quarter (i : Nat) : List Item := if D.windows = 0 then [] else [.number i]

/-- LIFT number k, for n points: each is input 60 + i, at a multiple of eight bytes. -/
def lift (k n : Nat) : Run :=
  let w := D.form.size / 8 + 1
  let r := D.make 99 [.number 3] [] none (8 * w * n) 0 (2 * D.form.size * n) false
  { r with prog := D.extras.getD (19 + k) [], given := .data 0 (number9 0) 13 :: (List.range n).flatMap fun i => bytesGiven (r.in0At + w * i) (60 + i) (D.form.size + 1) }

def batches : List (List Nat) := let l := (D.extras.drop 7).take 12; if D.form.bits = 384 then l.set 6 [] else l

/-- The runs of a batch, by the numbers of Batch.tree.  Bands begin at element 32, and the heads lie behind five of them; numbers in in0 lie nine words apart. -/
def batch (i : Nat) : Run :=
  let (n, g, k) := (D.form.size, D.form.bits / 128, if D.form.bits = 521 then 88 else 96)
  let c := if (D.form.bits, D.form.limbs) = (384, 8) ∨ D.form.limbs = 11 then 0 else 1      -- as products leave them, where LESS and STEP count on that
  let result := result.take 2 ++ [Item.element 4 c 22, .element 5 c 23]
  let pairs (x y m h : Nat) : List Item := (List.range m).flatMap fun j => [.element (x + j) c (h + 2 * j), .element (y + j) 1 (h + 2 * j + 1)]
  let heads := pairs (32 + 5 * k) (33 + 5 * k + 12 * g) (12 * g) 1000
  let sums (m : Nat) : List Item := (List.range m).flatMap fun j => [.element (32 + j) D.form.entryClass (1000 + 2 * j), .element (32 + k + j) 1 (1000 + 2 * j + 1)]
  let (off, met) : Item × Item := (.element 12 1 30, .element 13 1 31)
  let apart (m : Nat) (before after : List Item) (in1 : Nat) :=
    let r := D.make 99 before after none (72 * m) in1 0 false
    { r with given := (D.make 99 before [] none 0 0 0 false).given ++ (List.range m).flatMap (fun j => bytesGiven (r.in0At + 9 * j) (100 + j) n) ++ bytesGiven r.in1At 1 in1 }
  let r := match i with
    | 0 => apart 6 [] [.number 0, .number 1] 0
    | 1 => apart 6 ([1, 2, 3, 4].map .number) [.number 1, .number 2] 16
    | 2 => D.make 99 [] (both ++ [off, met, Item.element 4 c 0, .element 5 c 0]) none 0 0 0 false
    | 3 => apart (14 * g) (Item.number 3 :: off :: met :: both) (off :: met :: heads) 0
    | 7 => D.make 99 [.number 0, .number 1] [.digits k] none 0 0 0 false
    | 8 => D.make 99 (met :: sums k ++ pairs (32 + 2 * k) (32 + 3 * k) k 2000) (met :: sums k) none 0 0 0 false
    | 9 => D.make 99 (both ++ result ++ sums k) result none 0 0 0 false
    | 10 => D.make 99 [off, met] [.number 0, .number 1] none 0 0 0 false
    | 11 => D.make 99 [.number 0, .number 1] [] none 0 0 n false
    | _ => D.make 99 (met :: both ++ heads) (met :: (List.range (min k (64 * g - k * (i - 4)))).flatMap fun j => [.element (32 + j) D.form.entryClass 0, .element (32 + k + j) D.form.entryClass 0]) none 0 0 0 false
  let ones := both ++ [Item.element 4 1 0, .element 5 1 0]
  let keeps : List Item := match i with
    | 0 | 2 => [] | 11 => [.number 1] | 1 => [.number 3, .number 4] | 3 => ones | 7 => off :: met :: both ++ result ++ sums k | 8 => off :: both ++ result | 9 => off :: met :: both | 10 => both ++ result
    | _ => off :: ones ++ heads
  { r with prog := D.batches.getD ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 7].getD i 0) [], keeps := keeps.flatMap D.cells }

/-- In place of a program whose routines are missing -/
def idle : Run := { D.make 16 [] [] none 0 0 0 false with prog := [0] }
/-- σ, η, t and H at place i of the stash, as inputs from 40 + 4i on -/
def stash (i : Nat) : List Item := [.element (80 + i) D.narrow (40 + 4 * i), .element (88 + i) D.narrow (41 + 4 * i), .element (72 + i) D.narrow (42 + 4 * i), .element (96 + i) D.narrow (43 + 4 * i)]
/-- The places that the piece for point j of count fills -/
def filled (x : Nat × Nat) : List Nat := ([2, 4, 0, 3, 5, 1].drop (6 / x.1 * x.2)).take (6 / x.1) ++ if x.2 = 0 then [6, 7] else []
def dealt : List Item := (List.range 32).flatMap (fun j => [Item.element (D.made + j) D.form.entryClass 0, .element (D.made + 32 + j) D.form.entryClass 0]) ++ scale

/-- The programs, by the numbers of cNumber. -/
def plain (i : Nat) : Run :=
  let n := D.form.size
  match i with
  | 0 => D.make 0 [] [] (if D.has 2 then none else some 1) n 0 (2 * n) true
  | 1 => if D.has 3 then D.make 1 [.number 2, .point 0, .point 1] [] none n 0 n true else
    D.make 1 (if D.method = 0 then scale else [.number 1, .number 6, .number 7] ++ scale.drop 2) [] (some (if D.method = 0 then 2 else 4)) n 0 n true
  | 2 => D.make 2 [.number 2] [] (if D.has 2 then none else some 1) n n (2 * n) true
  | 3 => D.make 3 [.number 2] ([.number 0, .number 1, .number 2] ++ both) none n n 0 false
  | 4 => D.make 4 [.number 1, .number 2] [.digits (2 * D.points + if D.top then 0 else 1)] none 0 0 0 false
  | 5 => D.make 5 (both ++ (if D.top then [] else begun 2) ++ picked (2 * D.points)) [.number 3, .element 2 2 0, .element 4 1 0] none 0 0 0 false
  | 6 => D.make 6 (both ++ .number 1 :: scale) result (some 2) 0 0 0 false
  | 7 => D.make 7 (both ++ result ++ begun 6 ++ picked D.points) [.number 2, .number 3, .element 2 2 0, .element 4 1 0] none 0 0 0 false
  | 9 => D.make 9 [.number 0, .number 1, .number 3] (.number 3 :: both ++ D.plane) none 0 0 0 false
  | 97 => D.make 9 [.number 0, .number 1, .number 3] (.number 3 :: both ++ D.plane) none 0 0 0 false
  | 10 => D.make 10 (both ++ D.plane ++ [.number 2]) ((List.range 32).flatMap (fun j => [Item.element (D.made + j) D.form.entryClass 0, .element (D.made + 32 + j) D.form.entryClass 0]) ++ scale) none 0 0 0 false
  | 11 => D.make 11 [.number 2] [.digits (D.points + 1)] none 0 0 0 false
  | 12 => D.make 12 [.number 2] [] (some 3) n 0 n true
  | 13 => D.make 13 (.number 2 :: D.quarter 1) (.digits (D.points + 1) :: D.quarter 3) none 0 0 0 false
  | 14 => D.make 14 (both ++ .number (if D.windows = 0 then 1 else 3) :: scale ++ picked D.points) [.number 3, .element 2 2 0, .element 4 1 0] (some 2) 0 0 0 false
  | 38 => D.lift 0 1 | 39 => D.lift 1 4 | 44 => D.lift 2 8 | 45 => D.lift 3 16
  | 15 => if D.has 6 then D.make 15 (both ++ [.work 0, .work 1, .work 2, .point 0, .point 1, .point 2]) [.number 3, .element 2 2 0, .element 4 1 0] none 0 0 0 false else if D.sums && D.has 3 then D.make 15 (both ++ [.number 1, .number 2, .point 0, .point 1, .point 2]) [.number 3, .element 2 2 0, .element 4 1 0] none 0 0 0 false else D.idle
  | 16 => if D.has 3 || D.has 6 then D.make 16 [.number 3, .point 0, .point 1] [] none 0 0 0 false else D.idle
  | 17 => { D.make 17 (if D.method = 0 then [] else both ++ D.plane ++ [.number 2])
      (if D.method = 0 then [] else (List.range 32).flatMap (fun j => [Item.element (D.tabled + j) D.form.entryClass 0, .element (D.tabled + 32 + j) D.form.entryClass 0]) ++ scale.drop 2) none 0 0 0 false with prog := if D.method = 0 then [0] else D.tabling }
  | 18 => if D.has 6 then D.make 18 [.number 1, .number 2, .point 0, .point 1, .point 2] [.work 0, .work 1, .work 2, .point 0, .point 1, .point 2] none 0 0 0 false else if D.has 3 then D.make 18 [.number 1, .point 0, .point 1, .point 2] result none 0 0 0 false else D.idle
  | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 => D.batch (i - 50)
  | 23 => D.make 23 (both ++ (List.range 7).flatMap D.stash ++ [.number 2]) D.dealt none 0 0 0 false
  | 24 => D.make 24 [.number 2] [.digits (D.points + 1)] none 0 0 0 false
  | 25 => D.make 25 (both ++ .number 1 :: scale ++ picked D.points) (.number 3 :: result) (some 2) 0 0 0 false
  | 26 => D.make 26 (.number 0 :: .number 1 :: result) [.number 3, .number 2] none 0 0 0 false
  | 46 => D.make 7 (both ++ result ++ begun 6 ++ picked D.points) (.number 2 :: .number 3 :: result) none 0 0 0 false
  | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 => D.make i (both ++ D.plane) ((filled (pieceOf i)).flatMap D.stash) none 0 0 0 false
  | 20 => D.make 20 scale [] (some 2) n 0 (2 * n) true
  | 21 => D.make 21 [] [] (some 1) (8 * n) 0 (16 * n) true
  | 98 => { D.make 98 [] digested none (8 * D.stride) 0 0 true with
      prog := (List.range 8).flatMap (fun i => [2 + 2 ^ 8 * min D.stride n + 2 ^ 16 * slot 19 + 2 ^ 48 * (D.stride * i), 5 + (2 ^ 16 + 2 ^ 32) * slot 19 + 2 ^ 48 * slot 4,
        9 + 2 ^ 8 + 2 ^ 16 * (fieldAt + (568 + i) * D.form.unit) + 2 ^ 32 * slot 19]) ++ [0] }
  | 22 => D.make 22 digested [] (some 1) (8 * n) (8 * n) (16 * n) true
  | _ => D.make 8 [.number 0, .element 2 2 20, .element 4 1 22] [.number 3, .number 2] none 0 0 0 false

def run (i : Nat) : Run :=
  { D.plain i with keeps := (D.plain i).keeps ++ (if i = 98 then List.range (slot 17) else []) ++ (match i with
      | 3 => scale ++ [.point 0, .point 1, .point 2] | 15 => [.number 0] | 18 => (if D.has 6 then [Item.number 0] else [.number 0, .number 1, .number 2]) ++ both | 16 => [.number 2, .point 0, .point 1, .point 2] | 4 => .number 0 :: both | 5 => [.number 0] | 6 | 13 | 14 => [Item.number 0, .number 1, .number 2] ++ both ++ scale
      | 7 | 46 => [Item.number 0, .number 1] ++ both ++ scale | 8 => [.number 0, .element 2 2 0, .element 4 1 0] | 9 => [.number 0, .number 1, .number 2] | 10 => both | 17 => if D.method = 0 then [] else both
      | 11 => [Item.number 0, .number 1] ++ both ++ scale ++ result | 97 => [Item.number 0, .number 1, .number 2] ++ (List.range 8).flatMap D.stash | 23 => both | 24 | 25 => [Item.number 0, .number 1, .number 2] ++ both ++ scale
      | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 => .number 2 :: both ++ ((List.range 8).filter (!(filled (pieceOf i)).contains ·)).flatMap D.stash | _ => [] : List Item).flatMap D.cells }

/-- The events of the writer of comb i, but for the copies of the start that fill its table -/
def events (i : Nat) : List Event := (D.writers.getD i []).filter fun
  | .table [_, _, _, off, first, _, _] => (D.comb i).at'.idxOf off < (D.comb i).shape.count || first == 0
  | _ => true

/-- The runs of the writer of comb i, each with the groups of cells that C reads after it: T3, the entries of tables, and for a point seen once the start, F² and F³. -/
def pieces (i : Nat) : List (List Nat × List Arg) :=
  let l := (D.events i).foldr (init := ([], [])) fun
    | .run p, x => ((p, x.2) :: x.1, [])
    | .table (a :: b :: n :: _), x => (x.1, (List.range n).flatMap (fun j => [Arg.elem D.form.entryClass (D.form.element (a + j)), .elem D.form.entryClass (D.form.element (b + j))]) ++ x.2)
    | _, x => x
  l.1.zipIdx.map fun x => (x.1.1, (if x.2 = 0 then [.data 0 (number9 (slot (t0 + 3)))] else []) ++ x.1.2 ++
    if i = 2 ∧ x.2 + 1 = l.1.length then [12, 13, 10, 11].map fun e => .elem 1 (D.form.element e) else [])

/-- Where the calls of table put the entries: table and place. -/
def places' (i : Nat) : List (Nat × Nat) := (D.events i).flatMap fun
  | .table [_, _, n, off, first, _, _] => (List.range n).map fun j => ((D.comb i).at'.idxOf off, first + j)
  | _ => []

/-- The same for the tables of a method -/
def windowPlaces : List (Nat × Nat) := (D.writers.getD 2 []).filterMap fun
  | .table [_, _, _, off, first, _, _] => some ((D.comb 4).at'.idxOf off, first)
  | _ => none

/-- x, y and 4b in T0, T1 and T3 (inputs 10, 11 and 13), the scale in T2 (input 12).  Comb 3 is that of a peer. -/
def writer : Run := D.make 99 [.number 0, .number 1, .number 3, .number 2] [] none 0 0 0 false
end Dump

def Dump.strided (D : Dump) (n : Nat) : Dump := { D with stride := n }

/-- The program that is only END 1 -/
def wipeRun (D : Dump) : Run := { prog := [256], consts := D.constants.zipIdx.map (·.swap), secret := true }

def Arg.cells : Arg → List Nat
  | .elem _ l | .data _ l => l
  | _ => []

/-- All runs of a writer as one function; the results after the status are the groups that C reads. -/
def writerFn (D : Dump) (i : Nat) : Isa.Fn × Array (List Lane) × List Arg :=
  let r := D.writer
  let t := (D.pieces i).foldl (init := (Tape.start r, [])) fun t x =>
    x.2.foldl (init := (t.1.run D.form r (.n r.nArg) x.1, t.2)) fun t a =>
      let l := List.range' (1 + t.1.more.size) a.cells.length
      ({ t.1 with more := t.1.more ++ t.1.read a.cells }, (match a with | .elem c _ => Arg.elem c l | _ => .data 0 l) :: t.2)
  let f := t.1.finish r
  (f.1, f.2, t.2.reverse)

end NistP.Small
