import NistP.Small.Check.Expect
/-! # Programs of the portable machine, unrolled, and their run on polynomials and terms (not trusted) -/
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase NistP.SmallBase.Trace
open Isa.Sym (Trie)

/-- What words::steps does, one element at a time; places are words of the memory. -/
inductive Op where
  | check (a b : Nat) | load (d a b n : Nat) | store (d a n : Nat) | wadd (d a b : Nat) | reduce (d a b : Nat) | wmul (d a b n : Nat)
  | invert (d a b count passes : Nat) (pub : Bool) | digits (d a n lo top : Nat) | set (d a : Nat) | get (d a : Nat)
  | mul (d a b : Nat) | sqr (d a : Nat) | add (d a b : Nat) | sub (d a b : Nat) | mov (d a : Nat) | scan (d a i off size : Nat) | dbl (d : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- An instruction of one word that does not jump. -/
def plain (L turns w : Nat) : Option (List Op) :=
  let (n, d, a, b) := (w / 2 ^ 8 % 256, w / 2 ^ 16 % 65536, w / 2 ^ 32 % 65536, w / 2 ^ 48)
  let each (f : Nat → Op) := some ((List.range n).map f)
  match w % 256 with
  | 1 => some [.check a b]
  | 2 => some [.load d a b n]
  | 3 => some [.store d a n]
  | 4 => some [.wadd d a b]
  | 5 => some [.reduce d a b]
  | 6 => some [.wmul d a b n]
  | 7 => some [.invert (d % 2048) a b (n % 16) (d / 2048) (n / 16 == 1)]
  | 8 => some [.digits d a n (b % 256) (b / 256)]
  | 9 => some [.set d a]
  | 10 => some [.get d a]
  | 11 => each fun i => .mul (d + L * i) (a + L * i) (b + L * i)
  | 12 => each fun i => .mul (d + L * i) (a + L * i) b
  | 13 => each fun i => .sqr (d + L * i) (a + L * i)
  | 14 => each fun i => .add (d + L * i) (a + L * i) (b + L * i)
  | 15 => each fun i => .sub (d + L * i) (a + L * i) (b + L * i)
  | 16 => each fun i => .mov (d + L * i) (a + L * i)
  | 17 => each fun i => .mov (d + L * i) (a + b * turns)
  | 21 => if n = 0 then none else some (.replicate n (.dbl (d + 4 * L)))
  | _ => none

def plains (L turns : Nat) : List Nat → Option (List Op)
  | [] => some []
  | w :: r => do pure ((← plain L turns w) ++ (← plains L turns r))

/-- The body of a loop for the turns t − 1 down to 0. -/
def turns (L : Nat) (body : List Nat) : Nat → Option (List Op)
  | 0 => some []
  | t + 1 => do pure ((← plains L t body) ++ (← turns L body t))

/-- The operations up to END, and whether it clears.  In a loop: its count and the body so far, last first. -/
def unroll (L : Nat) : Option (Nat × List Nat) → List Nat → Option (List Op × Bool)
  | _, [] => none
  | some (n, body), w :: r =>
    if w % 256 = 20 then do let x ← turns L body.reverse n; let y ← unroll L none r; pure (x ++ y.1, y.2) else unroll L (some (n, w :: body)) r
  | none, w :: r =>
    if w % 256 = 0 then some ([], w / 2 ^ 8 % 256 == 1)
    else if w % 256 = 19 then (if w / 2 ^ 8 % 256 = 0 then none else unroll L (some (w / 2 ^ 8 % 256, [])) r)
    else if w % 256 = 18 then
      match r with
      | [] => none
      | v :: r => if w / 2 ^ 8 % 256 = 0 then none else do
        let y ← unroll L none r
        pure ((List.range (w / 2 ^ 8 % 256)).map (fun i => .scan (w / 2 ^ 16 % 65536 + L * i) (w / 2 ^ 32 % 65536 + L * i) (w / 2 ^ 48 + i) (v % 2 ^ 32) (v / 2 ^ 32)) ++ y.1, y.2)
    else do let x ← plain L 0 w; let y ← unroll L none r; pure (x ++ y.1, y.2)

/-- A number: its term, whether that holds without conditions, and whether it is below p in any case. -/
structure Num where
  d : DT
  sure : Bool
  small : Bool

structure Sym where
  el : Trie (Nat × Poly) := .nil      -- by word: weight and residue
  nm : Trie Num := .nil      -- by slot
  dg : Trie DT := .nil
  out : Trie DT := .nil
  ok : DT := .num (2 ^ 64 - 1)
  passed : List (DT × DT) := []      -- checks that ok has passed
  zeroed : List (DT × DT) := []      -- those among the given ones that all output has passed
  needs : List (String × List DT) := []

/-- What does not change in a run. -/
structure Env where
  L : Nat
  p : Nat
  n : Nat
  words : Nat
  limbs : Nat
  passes : Nat
  kept : List (Nat × Nat)      -- ranges of words that are not written
  tabs : List (Nat × Nat × Nat)      -- offset, size and first input of the tables
  strings : List (Nat × Nat × Nat × Nat)      -- which input, first byte, number and length of the strings
  strong : Bool      -- all conditions are met
  out : Nat
  long : Nat      -- products of more atoms become atoms
  lone : Nat      -- the first input of the table with the start alone

variable (E : Env)

def free (a n : Nat) : Bool := E.kept.all fun r => a + n ≤ r.1 || r.2 ≤ a
def isEl (a : Nat) : Bool := 504 ≤ a && a + E.L ≤ 7704 && (a - 504) % E.L == 0
def isNm (a : Nat) : Bool := a < 250 && a % 10 == 0
def call (f : String) (l : List DT) : DT := .call f 0 (DT.list l)
def loadedFrom (h first n : Nat) : DT := call "load" ((List.range n).map fun j => .call "items" (first + j) (DT.list [.inp h]))
/-- One column is read from the words that hold it. -/
def part (a n top : Nat) (x : DT) : Option DT :=
  if n = 1 ∧ x ≠ .num 1 then (if a % 10 + top / 64 < 9 then some (call "ext" [x, .num (a % 10 * 64), .num (64 * (top / 64 + 1))]) else none) else if a % 10 = 0 then some x else none
/-- The digit of the start -/
def nought : DT := call "digits" [.num 1, .num 0, .num 0, .num 1]

section
variable {m : Type → Type} [Monad m] [Alternative m] (look : Atom → m Nat) (back : Nat → m Atom)

def times (long : Nat) (p q : Poly) : m Poly := do
  match ← Poly.mul look p q with
  | [(c, x)] => if x.length ≤ long then pure [(c, x)] else do pure [(c, [(← look (.poly [(1, x)]), 1)])]
  | r => pure r

def opt {α : Type} : Option α → m α
  | some a => pure a
  | none => failure
def must (c : Bool) : m Unit := if c then pure () else failure

/-- Weight 15 is for what was set from a number that is below p under conditions only. -/
def Sym.cell (s : Sym) (a : Nat) : Option (Nat × Poly) := if isEl E a then s.el.get a else none
def Sym.elem (s : Sym) (a : Nat) (most := 7) : Option (Nat × Poly) := (s.cell E a).filter (·.1 ≤ most)
def Sym.num (s : Sym) (a : Nat) : Option Num := if isNm a then s.nm.get (a / 10) else none
def Sym.putEl (s : Sym) (d c : Nat) (q : Poly) : Option Sym := if isEl E d && free E d E.L && c ≤ 15 then some { s with el := s.el.set d (c, q) } else none
def Sym.putNm (s : Sym) (d : Nat) (x : Num) : Option Sym := if isNm d && free E d 9 then some { s with nm := s.nm.set (d / 10) x } else none
def Sym.need (s : Sym) (f : String) (l : List DT) : Sym := { s with needs := (f, l) :: s.needs }
def sets (t : Trie DT) (a : Nat) (f : Nat → DT) : Nat → Trie DT
  | 0 => t
  | k + 1 => (sets t a f k).set (a + k) (f k)

def step (s : Sym) : Op → m Sym
  | .check a b => do
    let x ← opt (s.num a); let y ← opt (s.num b)
    pure { s with ok := call "check" [s.ok, x.d, y.d], passed := if x.sure && y.sure then (x.d, y.d) :: s.passed else s.passed }
  | .load d a b n => do
    let x ← opt (E.strings.find? fun x => x.1 == a && x.2.1 ≤ b && b + n ≤ x.2.1 + x.2.2.2); must (n ≤ 72)
    opt (s.putNm E d ⟨loadedFrom x.2.2.1 (b - x.2.1) n, true, false⟩)
  | .store d a n => do
    let x ← opt (s.num a); must (d + n ≤ E.out && n ≤ 72)
    pure { s with out := sets s.out d (fun j => .call "store" j (DT.list [s.ok, x.d, .num n])) n, zeroed := s.zeroed.filter s.passed.contains }
  | .wadd d a b => do
    let x ← opt (s.num a); let y ← opt (s.num b)
    opt (s.putNm E d ⟨call "add" [x.d, y.d], false, false⟩)
  | .reduce d a b => do
    let x ← opt (s.num a); let y ← opt (s.num b)
    opt ((s.need "reduce" [y.d, x.d]).putNm E d ⟨call "reduce" [y.d, x.d], false, x.small⟩)
  | .wmul d a b n => do
    let x ← opt (s.num d); let y ← opt (s.num a); must (b == 40 && n == E.words)
    opt ((s.need "mul" [.num E.n, x.d, y.d]).putNm E d ⟨call "mul" [.num E.n, x.d, y.d], false, false⟩)
  | .invert d a b count passes _ => do
    let x ← opt (s.num a); must ((b == 0 || b == 40) && count == E.limbs && passes == E.passes)
    let k := DT.num (if b = 0 then E.p else E.n)
    opt ((s.need "inverse" [k, x.d]).putNm E d ⟨call "inverse" [k, x.d], false, b == 0 && x.small⟩)
  | .digits d a n lo top => do
    let x ← opt (s.num (a / 10 * 10)); must (0 < n && d + n ≤ 216 && lo ≤ top && top ≤ lo + 13 && n * (top + 1) ≤ 576 && free E 250 54 && (x.sure || x.d != .num 1))
    let u ← opt (part a n top x.d)
    let t := sets s.dg d (fun j => .call "digits" j (DT.list [.num n, .num lo, .num top, u])) n
    pure { s with dg := ((t.erase (d + n)).erase (d + n + 1)).erase (d + n + 2) }
  | .set d a => do
    let x ← opt (s.num a)
    opt ((if x.small then s else s.need "set" [x.d]).putEl E d (if x.small || E.strong then 0 else 15) (← castOf look back (call "set" [x.d])))
  | .get d a => do
    let x ← opt (s.cell E a); must (x.1 ≤ 7 || x.1 == 15)
    opt (s.putNm E d ⟨← getOf look x.2, false, x.1 ≤ 7⟩)
  | .mul d a b => do
    let x ← opt (s.elem E a); let y ← opt (s.elem E b)
    opt (s.putEl E d 1 (← times look E.long x.2 y.2))
  | .sqr d a => do
    let x ← opt (s.elem E a)
    opt (s.putEl E d 1 (← times look E.long x.2 x.2))
  | .add d a b => do
    let x ← opt (s.elem E a); let y ← opt (s.elem E b)
    opt (s.putEl E d (max x.1 1 + max y.1 1) (x.2.add y.2))
  | .sub d a b => do
    let x ← opt (s.elem E a 14); let y ← opt (s.elem E b)
    opt (s.putEl E d 1 (x.2.sub y.2))
  | .mov d a => match s.cell E a with
    | some x => opt (s.putEl E d x.1 x.2)
    | none => do must (isEl E a && isEl E d && free E d E.L); pure { s with el := s.el.erase d }
  | .scan d a i off size => do
    let g ← opt (s.dg.get i); let h ← opt ((E.tabs.lookup off).bind fun t => if t.1 = size then some t.2 else none); must (i < 216 && (h != E.lone || g == nought))
    let x ← castOf look back (call "scan.x" [.inp h, g])
    let y ← castOf look back (call "scan.n" [.inp (h + 1), g])
    opt ((s.putEl E d 0 x).bind (·.putEl E a 0 y))
  | .dbl d => do
    let σ ← opt (s.elem E d); let η ← opt (s.elem E (d + E.L)); let t ← opt (s.elem E (d + 2 * E.L)); let h ← opt (s.elem E (d + 3 * E.L))
    let w := h.2.sub σ.2
    let e := w.sub t.2
    let tt ← times look E.long t.2 t.2
    let g ← times look E.long σ.2 e
    let ww ← times look E.long w w
    let ee ← times look E.long e e
    let f := g.sub ww
    let σ' ← times look E.long ee g
    let h' ← times look E.long tt f
    let t' ← times look E.long f f
    let η' ← times look E.long η.2 f
    opt ((((s.putEl E d 1 σ').bind (·.putEl E (d + E.L) 1 η')).bind (·.putEl E (d + 2 * E.L) 1 t')).bind (·.putEl E (d + 3 * E.L) 1 h'))

def steps : List Op → Sym → m Sym
  | [], s => pure s
  | o :: r, s => do steps r (← step E look back s o)

/-- What lies in memory before a run; the inputs of small are below p. -/
def enter (small : List Nat) (s : Sym) : Dump.Item → m Sym
  | .number i => do must (i < 8); pure { s with nm := s.nm.set (17 + i) ⟨.inp (10 + i), true, small.contains (10 + i)⟩ }
  | .element i w h => do must (isEl E (504 + i * E.L) && w ≤ 7); pure { s with el := s.el.set (504 + i * E.L) (w, ← castOf look back (.inp h)) }
  | .fixed i n => do must (isEl E (504 + i * E.L)); pure { s with el := s.el.set (504 + i * E.L) (0, if n = 0 then [] else [(n, [])]) }
  | .digits _ => pure s
  | .point _ | .work _ => failure

def enters (small : List Nat) : List Dump.Item → Sym → m Sym
  | [], s => pure s
  | x :: r, s => do enters small r (← enter E look back small s x)

/-- A group of cells that is read after a run. -/
def Sym.show (s : Sym) : Arg → m DT
  | .elem c (a :: r) => do
    let x ← opt (s.elem E a); must (x.1 ≤ c && a :: r == List.range' a E.L)
    getOf look x.2
  | .data 0 (a :: r) => do
    let x ← opt (s.num a); must (a :: r == number9 a)
    pure x.d
  | _ => failure

def Sym.leave (D : Dump) (s : Sym) : Dump.Item → m (List DT)
  | .number i => do pure [← s.show E look (.data 0 (number9 (slot (t0 + i))))]
  | .element i w _ => do pure [← s.show E look (.elem w (D.form.element i))]
  | .fixed i _ => do pure [← s.show E look (.elem 0 (D.form.element i))]
  | .digits n => do must (n ≤ 216); each (fun j => opt (s.dg.get j)) (List.range n)
  | .point _ | .work _ => failure
end

/-- The slots of constants. -/
def start (D : Dump) (p : Nat) (watch : List (DT × DT)) : Sym :=
  { nm := (List.range 17).foldl (fun t i => t.set i ⟨.num (D.constant i), true, D.constant i < p⟩) .nil, zeroed := watch }

/-- The arguments of Dump.make for run i, the cells that it keeps, and the inputs that are below p. -/
structure Job where
  before : List Dump.Item
  after : List Dump.Item
  comb : Option Nat := none
  in0 : Nat := 0
  in1 : Nat := 0
  out : Nat := 0
  secret : Bool := false
  keeps : List Dump.Item := []
  small : List Nat := []
  long : Nat := 1000000
  strings : List (Nat × Nat × Nat × Nat) := [(0, 0, 0, in0), (1, 0, 1, in1)]
  strong : Bool := false

open Dump in
def job (D : Dump) (i : Nat) : Job :=
  let n := D.form.size
  match i with
  | 0 => { before := [], after := [], comb := some 1, in0 := n, out := 2 * n, secret := true }
  | 1 => if D.method = 0 then { before := scale, after := [], comb := some 2, in0 := n, out := n, secret := true }
    else { before := [.number 1, .number 6, .number 7] ++ scale.drop 2, after := [], comb := some 4, in0 := n, out := n, secret := true }
  | 2 => { before := [.number 2], after := [], comb := some 1, in0 := n, in1 := n, out := 2 * n, secret := true }
  | 3 => { before := [.number 2], after := [.number 0, .number 1, .number 2] ++ both, in0 := n, in1 := n, keeps := scale ++ [.point 0, .point 1, .point 2] }
  | 4 => { before := [.number 1, .number 2], after := [.digits (2 * D.points + if D.top then 0 else 1)], keeps := .number 0 :: both }
  | 5 => { before := both ++ (if D.top then [] else begun 2) ++ picked (2 * D.points), after := [.number 3, .element 2 2 0, .element 4 1 0], keeps := [.number 0] }
  | 6 => { before := both ++ .number 1 :: scale, after := Dump.result, comb := some 2, keeps := [Item.number 0, .number 1, .number 2] ++ both ++ scale }
  | 7 => { before := both ++ Dump.result ++ begun 6 ++ picked D.points, after := [.number 2, .number 3, .element 2 2 0, .element 4 1 0], keeps := [Item.number 0, .number 1] ++ both ++ scale }
  | 8 => { before := [.number 0, .element 2 2 20, .element 4 1 22], after := [.number 3, .number 2], keeps := [.number 0, .element 2 2 0, .element 4 1 0], small := [10] }
  | 9 => { before := [.number 0, .number 1, .number 3], after := .number 3 :: both ++ D.plane, keeps := [.number 0, .number 1, .number 2], small := [10, 11, 13] }
  | 10 => { before := both ++ D.plane ++ [.number 2], keeps := both, small := [12],
            after := (List.range 32).flatMap (fun j => [Item.element (D.made + j) D.form.entryClass 0, .element (D.made + 32 + j) D.form.entryClass 0]) ++ scale }
  | 11 => { before := [.number 2], after := [.digits (D.points + 1)], keeps := [Item.number 0, .number 1] ++ both ++ scale ++ Dump.result }
  | 12 => { before := [.number 2], after := [], comb := some 3, in0 := n, out := n, secret := true, small := [12] }
  | 13 => { before := [.number 2], after := [.digits (D.points + 1)], keeps := [Item.number 0, .number 1, .number 2] ++ both ++ scale }
  | 14 => { before := both ++ .number 1 :: scale ++ picked D.points, after := [.number 3, .element 2 2 0, .element 4 1 0], comb := some 2,
            keeps := [Item.number 0, .number 1, .number 2] ++ both ++ scale }
  | 15 => { before := [], after := [], keeps := [.number 0] }
  | 16 => { before := [], after := [], keeps := [.number 2, .point 0, .point 1, .point 2] }
  | 17 => { before := both ++ D.plane ++ [.number 2], keeps := both, small := [12],
            after := (List.range 32).flatMap (fun j => [Item.element (D.tabled + j) D.form.entryClass 0, .element (D.tabled + 32 + j) D.form.entryClass 0]) ++ scale.drop 2 }
  | _ => { before := [.number 0, .element 2 2 20, .element 4 1 22], after := [.number 3, .number 2], small := [10] }

def prog (D : Dump) (i : Nat) : List Nat := if i = 17 then D.tabling else if 15 ≤ i then [0] else D.programs.getD (Dump.cNumber i) []
def range (D : Dump) (x : Dump.Item) : Nat × Nat := ((D.cells x).headD 0, (D.cells x).headD 0 + (D.cells x).length)
def tabs (D : Dump) (c : Comb) : List (Nat × Nat × Nat) :=
  (List.range (c.at'.length - 1)).map fun m => (c.at'.getD m 0, (c.at'.getD (m + 1) 0 - c.at'.getD m 0) / 2 / D.form.limbs, 100 + 2 * m)

def env (D : Dump) (j : Job) : Env :=
  ⟨D.form.limbs, D.constant 0, D.constant 4, (D.form.bits + 63) / 64, (D.form.bits + 6) / 60 + 1, ((129 * D.form.bits - 110 + 55) / 56 + 59) / 60,
    (0, if j.secret then 80 else 170) :: j.keeps.map (range D), (j.comb.map fun c => tabs D (D.comb c)).getD [], j.strings, j.strong, j.out, j.long,
    100 + 2 * (D.comb (j.comb.getD 0)).shape.count⟩

def watched (D : Dump) (i : Nat) : List (DT × DT) :=
  (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []).map fun h => (loaded h D.form.size, .num (D.constant 4))

section
variable {m : Type → Type} [Monad m] [Alternative m] (look : Atom → m Nat) (back : Nat → m Atom) (D : Dump)

/-- The tree of a program that refuses the numbers of watch out of range. -/
def treeFor (prog : List Nat) (j : Job) (watch : List (DT × DT)) : m (RTree DT) := do
  let E := env D j
  let u ← opt (unroll E.L none prog)
  let s ← steps E look back u.1 (← enters E look back j.small j.before (start D E.p watch))
  must ((u.2 → j.secret) && watch.all fun x => s.passed.contains x && s.zeroed.contains x)
  let o ← each (fun k => opt (s.out.get k)) (List.range j.out)
  let r ← each (s.leave E look D) j.after
  pure (.ret s.needs (call "status" [s.ok] :: o ++ r.flatten))
def tree (i : Nat) : m (RTree DT) := treeFor look back D (prog D i) (job D i) (watched D i)

def chain (E : Env) : List (List Nat × List Arg) → Sym → m (Sym × List DT)
  | [], s => pure (s, [])
  | x :: l, s => do
    let u ← opt (unroll E.L none x.1)
    must (!u.2)
    let t ← steps E look back u.1 { s with ok := .num (2 ^ 64 - 1), passed := [] }
    let v ← each (t.show E look) x.2
    let r ← chain E l t
    pure (r.1, v ++ r.2)

def writing (i : Nat) : Job := { before := [.number 0, .number 1, .number 3, .number 2], after := [], small := if i = 3 then [10, 11, 12, 13] else [10, 11, 13], long := 4 }

/-- The tree of the writer of comb i. -/
def writerTree (i : Nat) : m (RTree DT) := do
  let E := env D (writing i)
  let r ← chain look back E (D.pieces i) (← enters E look back (writing i).small (writing i).before (start D E.p []))
  pure (.ret r.1.needs r.2)
end

def sig (A : Atoms) (long : Nat) : Sig (Option Poly) (Option DT) := { A.sig with mul a b := do times A.look long (← a) (← b) }
def runOk (D : Dump) (i : Nat) (A : Atoms) : Bool := A.ordered && (tree A.look A.back D i).any (fits noNeed [] (Expect.program A.sig D.consts i))
def writerOk (D : Dump) (i : Nat) (A : Atoms) : Bool := A.ordered && (writerTree A.look A.back D i).any (fits noNeed [] (Expect.writer (sig A 4) D.consts i))
/-- Enters an unknown, but not twice a sum that is one already (a search) -/
def enterNew (a : Atom) : StateT Atoms Option Nat := fun A => match a with
  | .poly p@(_ :: _ :: _) => if (p.half.bind fun q => A.look (.poly q)).isSome then none else Atoms.enter a A
  | _ => Atoms.enter a A
def gathered (t : StateT Atoms Option (RTree DT)) : Atoms := ((t {}).map (·.2)).getD {}

end NistP.Small.Aeneas.Port
