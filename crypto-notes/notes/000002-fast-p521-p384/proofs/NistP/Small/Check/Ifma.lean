import NistP.Small.Check.Judge
import NistP.Small.Check.IfmaBounds
import NistP.Small.Check.IfmaTurns
import NistP.Kernel.Written
/-!
# TWICE and STEP on IFMA (a search; not trusted)

Both are loops of rounds of four multiplications (gen/ifmaloops.go).  They are cut at the fence that the shared product may have, so that no piece
depends on PACE.  For P-521 it ends the product: a piece finishes the round before from its columns, forms the factors of the next round and multiplies them.
For P-384 it begins the product, which is a piece of its own.
-/
namespace NistP.Small.X86.Ifma

/-- Names of the results, the factors, and the sums that are added to the products in turn; a digit is a lane of the products. -/
structure Round where
  (out a b : String)
  add : String := "_ _ _ _"
  times : List Nat := [1, 1, 1, 1]      -- at last
  deriving Inhabited

def twiceRounds : List Round := [{ out := "ee G u tt", a := "H-s-t H-s-t H-s t", b := "H-s-t s H-s t" }, { out := "s eta t H", a := "G G-u G-u G-u", b := "ee eta G-u tt" }]
def stepRounds : List Round := [
  { out := "r I M _", a := "n b-X -m _", b := "e b-X e _", add := "_ _ w _, -2 _ _ _", times := [1, 4, 2, 1] },
  { out := "E _ d _", a := "r I M _", b := "r b+X+X b-X _", add := "-1 _ _ _" },
  { out := "K EE j _", a := "E E d _", b := "r E I _", add := "2+0 _ 0 _" },
  { out := "D EEE jM z", a := "K EE j z", b := "d E M EE" },
  { out := "e X w b", a := "e x K v", b := "EEE z jM+EE z", add := "_ D _ _" }]
/-- Loop 0 is TWICE, loop 1 is STEP. -/
def rounds (loop : Nat) : List Round := if loop = 0 then twiceRounds else stepRounds
/-- What STEP reads beside its results: register, element, class. -/
def others : List (String × Nat × Int × Nat) := [("x", 11, 0, 0), ("v", 11, -1, 0), ("n", 13, 0, 1), ("m", 13, 1, 1)]

def fields (s : String) : List String := (s.splitOn " ").filter (· != "")
def terms (s : String) : List (Bool × String) := (((s.replace "-" "+-").splitOn "+").filter fun t => t != "" && t != "_").map fun t => (t.startsWith "-", t.replace "-" "")

/-- A lane of registers (1: the columns of the round before, 2 and 3: the factors), or an element in memory. -/
inductive Var where
  | held (kind lane : Nat) | named (s : String)
  deriving BEq, Inhabited
abbrev Sum := List (Bool × Var)

/-- Result j of round i is element 4i + j. -/
def place (l : List Round) (s : String) : Nat := (l.flatMap (fields ·.out)).idxOf s

def results (r : Round) : List Sum :=
  (r.add.splitOn ",").foldl (fun c g => (c.zip (fields g)).map fun x => x.1 ++ (terms x.2).flatMap fun t =>
    match t.2.toNat? with | some k => (c.getD k []).map fun u => (u.1 != t.1, u.2) | none => [(t.1, .named t.2)]) ((List.range 4).map fun l => [(false, .held 1 l)])

/-- A factor of round j, in which the results of round j − 1 are still sums. -/
def factor (l : List Round) (j : Nat) (s : String) : Sum := (terms s).flatMap fun t =>
  if place l t.2 / 4 + 1 = j then ((results (l.getD (j - 1) default)).getD (place l t.2 % 4) []).map fun u => (u.1 != t.1, u.2) else [(t.1, .named t.2)]

/-- The number by which such a factor is multiplied -/
def scale (l : List Round) (j : Nat) (s : String) : Nat := if place l s / 4 + 1 = j then (l.getD (j - 1) default).times.getD (place l s % 4) 1 else 1

/-- Classes from 200 on: the results of round j (kind 0), its columns and its factors.  Loop 2 is MUL. -/
def classOf (loop j kind lane : Nat) : Nat := 200 + 100 * loop + 16 * j + 4 * kind + lane

/-- A base: its arguments with their classes, the class of its result, its factors (or one sum), and where the result lies. -/
structure Piece where
  base : String
  vars : List (Var × Nat)
  out : Nat
  a : Sum
  b : Option Sum
  lane : Nat
  kind : Nat
  times : Nat := 1      -- of a

/-- Columns may hold a number more than the product, which the carry takes off. -/
def Piece.expr (x : Piece) (more : Nat → Nat) : Expr :=
  let var (v : Var) :=
    let c := more ((x.vars.lookup v).getD 0)
    let e := Expr.var ((x.vars.map (·.1)).idxOf v)
    if c = 0 then e else .sub e (.num c)
  let sum : Sum → Expr
    | (false, v) :: r => r.foldl (fun e t => (if t.1 then Expr.sub else .add) e (var t.2)) (var v)
    | r => r.foldl (fun e t => (if t.1 then Expr.sub else .add) e (var t.2)) (.num 0)
  let a := if x.times = 1 then sum x.a else .mul (.num x.times) (sum x.a)
  let e := match x.a, x.b with      -- a sign stays outside of products
    | [(true, v)], b => .sub (.num 0) (.mul (var v) (b.elim (.num 1) sum))
    | _, b => b.elim a fun b => .mul a (sum b)
  if more x.out = 0 then e else .add e (.num (more x.out))

def name (loop j : Nat) (kind : String) (k : Nat) := s!"{if loop = 0 then "twice" else "step"}{j}{kind}{k}"

/-- Piece j of a loop: the results of round j − 1, and the columns or the factors of round j. -/
def pieces (limbs loop j : Nat) : List Piece :=
  let l := rounds loop
  let cls : Var → Nat
    | .held _ k => classOf loop (j - 1) 1 k
    | .named s => ((others.lookup s).map (·.2.2)).getD (classOf loop (place l s / 4) 0 (place l s % 4))
  let vars (s : Sum) := (s.map (·.2)).eraseDups.map fun v => (v, cls v)
  (if j = 0 then [] else (l[j - 1]?.map fun r => ((fields r.out).zip (results r)).zipIdx.filterMap fun x =>
    if x.1.1 == "_" then none else some ⟨name loop j "r" x.2, vars x.1.2, classOf loop (j - 1) 0 x.2, x.1.2, none, x.2, 0, r.times.getD x.2 1⟩).getD []) ++
  (l[j]?.map fun r => ((fields r.a).zip (fields r.b)).zipIdx.flatMap fun x =>
    let (a, b) := (factor l j x.1.1, factor l j x.1.2)
    if x.1.1 == "_" then [] else if limbs = 11 then [⟨name loop j "c" x.2, vars (a ++ b), classOf loop j 1 x.2, a, some b, x.2, 1, scale l j x.1.1⟩]
    else [⟨name loop j "a" x.2, vars a, classOf loop j 2 x.2, a, none, x.2, 2, scale l j x.1.1⟩, ⟨name loop j "b" x.2, vars b, classOf loop j 3 x.2, b, none, x.2, 3, 1⟩]).getD []

/-- The product of round j, for P-384 -/
def products (loop j : Nat) : List Piece := ((fields ((rounds loop).getD j default).a).zipIdx.filter (·.1 != "_")).map fun x =>
  ⟨name loop j "c" x.2, [(.held 2 x.2, classOf loop j 2 x.2), (.held 3 x.2, classOf loop j 3 x.2)], classOf loop j 1 x.2, [(false, .held 2 x.2)], some [(false, .held 3 x.2)], x.2, 1, 1⟩

/-- On entry TWICE adds a bias, a multiple of p, to its state. -/
def raises : List Piece := ["s", "eta", "t", "H"].zipIdx.map fun x => ⟨s!"raise{x.2}", [(.named x.1, 0)], classOf 0 1 0 x.2, [(false, .named x.1)], none, x.2, 0, 1⟩

/-- ADD, SUB and MUL, whose columns P-521 carries apart -/
def plain (limbs : Nat) : List Piece :=
  let (a, b) := (Var.named "a", Var.named "b")
  [⟨"plus", [(a, 100), (b, 1)], 0, [(false, a), (false, b)], none, 0, 0, 1⟩, ⟨"minus", [(a, 1), (b, 1)], 0, [(false, a), (true, b)], none, 0, 0, 1⟩,
    ⟨"mul", [(a, 1), (b, 1)], if limbs = 8 then 0 else classOf 2 0 1 0, [(false, a)], some [(false, b)], 0, 0, 1⟩, ⟨"carry", [(a, classOf 2 0 1 0)], 0, [(false, a)], none, 0, 0, 1⟩]

/-- What CHORD reads and writes: register and class.  t and r wait in the places of x2 and n2; W and C may be one element for all pairs. -/
def chordAt : List (String × Nat × Nat) := [("x1", 7, 0), ("X", 7, 0), ("m", 6, 0), ("W", 2, 0), ("n1", 9, 1), ("N", 9, 0), ("x2", 10, 0), ("t", 10, classOf 3 0 0 0),
  ("n2", 12, 1), ("r", 12, classOf 3 2 0 0), ("C", 13, 0)]
/-- The result, what is taken off the product, and the factors -/
def chordRounds : List (String × String × String × String) := [("t", "_", "W", "x1+x2"), ("X", "-t", "m", "m"), ("r", "_", "C", "n1+n2"), ("N", "-r", "m", "X+X-t")]

/-- Piece j of CHORD in one lane; 10 + j is the product of round j, for P-384. -/
def chords (limbs j lane : Nat) : List Piece :=
  let sum (s : String) : Sum := (terms s).map fun t => (t.1, .named t.2)
  let cls (s : String) := ((chordAt.lookup s).map (·.2)).getD 0
  let vars (s : Sum) := (s.map (·.2)).eraseDups.map fun v => (v, match v with | .held .. => classOf 3 (j - 1) 1 0 | .named s => cls s)
  if 10 ≤ j then [⟨s!"chord{j - 10}c", [(.held 2 lane, classOf 3 (j - 10) 2 0), (.held 3 lane, classOf 3 (j - 10) 3 0)], classOf 3 (j - 10) 1 0, [(false, .held 2 lane)], some [(false, .held 3 lane)], lane, 1, 1⟩] else
  (if j = 0 then [] else (chordRounds[j - 1]?.map fun r => let a := (false, .held 1 lane) :: sum r.2.1; [⟨s!"chord{j}r", vars a, cls r.1, a, none, lane, 0, 1⟩]).getD []) ++
  (chordRounds[j]?.map fun r =>
    let (a, b) := (sum r.2.2.1, sum r.2.2.2)
    if limbs = 11 then [⟨s!"chord{j}c", vars (a ++ b), classOf 3 j 1 0, a, some b, lane, 1, 1⟩]
    else [⟨s!"chord{j}a", vars a, classOf 3 j 2 0, a, none, lane, 2, 1⟩, ⟨s!"chord{j}b", vars b, classOf 3 j 3 0, b, none, lane, 3, 1⟩]).getD []

def all (limbs : Nat) : List Piece := plain limbs ++ raises ++ ([(0, 2), (1, 5)].flatMap fun (loop, n) =>
  (List.range (n + 1)).flatMap fun j => pieces limbs loop j ++ if limbs = 8 then products loop j else []) ++
  ((List.range 5 ++ if limbs = 8 then List.range' 10 4 else []).flatMap (chords limbs · 0))
def bases : List String := ((all 8).drop 3).map (·.base) ++ (List.range (max links384.length links521.length)).map (s!"link{·}")

/-- Bases with the classes of their arguments, the class of the result, its value, and the arguments that may be zeros. -/
def table (limbs : Nat) (more : List (Nat × Nat)) : List (String × List Nat × Nat × Expr × List Nat) :=
  (all limbs).map fun x => (x.base, x.vars.map (·.2), x.out, x.expr fun c => (more.lookup c).getD 0, (x.vars.zipIdx.filter (·.1.2 < 200)).map (·.2))
written compiled table384 : List (String × List Nat × Nat × Expr × List Nat) := table 8 more384
written compiled table521 : List (String × List Nat × Nat × Expr × List Nat) := table 11 more521

def link (limbs : Nat) (base : String) : Option Link := ((if limbs = 8 then links384 else links521).zipIdx.find? fun x => s!"link{x.2}" == base).map (·.1)
def linked (limbs : Nat) (base : String) : Option (List Lane) := (link limbs base).map ([·.lane])

def lanes (limbs : Nat) (base : String) : Option (List Lane) := linked limbs base <|> ((if limbs = 8 then table384 else table521).lookup base).map fun x =>
  let l : Lane := { name := "", ins := x.1.zipIdx.map fun v => .elem v.1 (List.range' (limbs * v.2) limbs), outs := [.elem x.2.1 (List.range limbs) x.2.2.1] }
  l :: x.2.2.2.map l.zeroed

end NistP.Small.X86.Ifma
