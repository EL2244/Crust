import Isa.IR
/-!
# Lanes of 32 bits as words

Vector code keeps two signed limbs of 32 bits in a word.  `lift` rewrites a word function into one whose inputs and results
are such halves, sign extended, each in a word of its own, and which drops the cuts to 32 bits that nothing observes.
`LanesSound.lean` shows that it computes the halves of what the function computes.
-/
namespace NistP.Arith.Lanes
open Isa

inductive Part where
  | word | lo | hi
  deriving DecidableEq, Repr, Inhabited

/-- A word, or one of its halves as a signed number. -/
def Part.get : Part → W → W
  | .word, w => w
  | .lo, w => BitVec.ofInt 64 (W.sval w 32)
  | .hi, w => BitVec.ofInt 64 (W.sval (w >>> 32) 32)

/-- The named parts of the words of a list. -/
def pick (l : List (Nat × Part)) (x : List W) : List W := l.map fun e => e.2.get (x.getD e.1 0)

/-- The low byte of an old node is `o` of the bytes of `a` at `i` and of `b` at `j`. -/
structure Byte where
  o : Op
  a : Atom
  i : Nat
  b : Atom
  j : Nat
  deriving DecidableEq

/-- What is known of an old node: it agrees with `a` in its low `k` bits, and its upper half with the low half of `hi`. -/
structure Ent where
  a : Atom := .c 0
  k : Nat := 0
  hi : Option Atom := none
  byte : Option Byte := none
  lo' : Option Atom := none      -- the halves themselves, sign extended
  hi' : Option Atom := none
  deriving Inhabited

def Ent.ofAtom (m : Array Ent) (narrow : Bool) : Atom → Ent
  | .c v => if narrow then ⟨.c (Part.lo.get v), 32, none, none, none, none⟩ else ⟨.c v, 64, some (.c (v >>> 32)), none, none, none⟩
  | .n i => m.getD i {}

/-- An atom and an offset at which it holds the bits of the slice. -/
def piece (m : Array Ent) (s : Slice) : Option (Atom × Nat) :=
  let e := Ent.ofAtom m false s.src
  if s.lo + s.len ≤ e.k then some (e.a, s.lo)
  else if 32 ≤ s.lo && s.lo + s.len ≤ 64 then e.hi.map (·, s.lo - 32) else none

/-- The statements written so far, and the number of the next node. -/
structure Out where
  body : Array Stmt
  n : Nat

def emit (out : Out) (s : Stmt) : Out × Atom := (⟨out.body.push s, out.n + s.width⟩, .n out.n)

def shifted (out : Out) (p : Atom × Nat) : Out × Atom :=
  if p.2 = 0 then (out, p.1) else emit out (.op .sar p.1 (.c (BitVec.ofNat 64 p.2)) (.c 0))

def ring : Op → Bool
  | .add | .sub | .mul | .and | .or | .xor => true
  | _ => false

def bitwise : Op → Bool
  | .and | .or | .xor => true
  | _ => false

/-- A bitwise operation on both halves. -/
def halves (m : Array Ent) (out : Out) (o : Op) (a b : Atom) : Out × Ent :=
  let x := Ent.ofAtom m true a
  let y := Ent.ofAtom m true b
  let r := emit out (.op o x.a y.a (.c 0))
  match piece m ⟨a, 32, 32⟩, piece m ⟨b, 32, 32⟩ with
  | some p, some q =>
    let u := shifted r.1 p
    let v := shifted u.1 q
    let w := emit v.1 (.op o u.2 v.2 (.c 0))
    (w.1, ⟨r.2, min x.k y.k, some w.2, none, none, none⟩)
  | _, _ => (r.1, ⟨r.2, min x.k y.k, none, none, none, none⟩)

def stepOp (m : Array Ent) (out : Out) (narrow : Bool) (o : Op) (a b c : Atom) : Out × Ent :=
  let x := Ent.ofAtom m narrow a
  let y := Ent.ofAtom m narrow b
  if ring o then
    let r := emit out (.op o x.a y.a (.c 0))
    (r.1, ⟨r.2, min x.k y.k, none, none, none, none⟩)
  else
    let x := Ent.ofAtom m false a
    let y := Ent.ofAtom m false b
    let z := Ent.ofAtom m false c
    match o with
    | .mul32s =>
      if 32 ≤ x.k && 32 ≤ y.k then let r := emit out (.op o x.a y.a (.c 0)); (r.1, ⟨r.2, 64, none, none, none, none⟩) else (out, {})
    | .sext w =>
      if w ≤ x.k then let r := emit out (.op o x.a (.c 0) (.c 0)); (r.1, ⟨r.2, 64, none, none, none, none⟩) else (out, ⟨x.a, x.k, none, none, none, none⟩)
    | _ =>
      if x.k = 64 && y.k = 64 && z.k = 64 then let r := emit out (.op o x.a y.a z.a); (r.1, ⟨r.2, 64, none, none, none, none⟩) else (out, {})

def whole (m : Array Ent) (out : Out) (l : List Slice) : Out × Ent :=
  match l.mapM fun s => (piece m s).map fun p => (⟨p.1, p.2, s.len⟩ : Slice) with
  | some l' => let r := emit out (.cat l'); (r.1, ⟨r.2, 64, none, none, none, none⟩)
  | none => (out, {})

/-- A concatenation of which the low half is used. -/
def narrowCat (m : Array Ent) (out : Out) (l : List Slice) : Out × Ent :=
  match l with
  | s :: r =>
    if 32 ≤ s.len then
      match piece m { s with len := 32 } with
      | some p => let v := shifted out p; (v.1, ⟨v.2, 32, none, none, none, none⟩)
      | none => (out, {})
    else match r with
      | t :: _ =>
        if s.src = .c 0 && 32 ≤ s.len + t.len then
          match piece m { t with len := 32 - s.len } with
          | some p =>
            let v := shifted out p
            let w := emit v.1 (.op .shl v.2 (.c (BitVec.ofNat 64 s.len)) (.c 0))
            (w.1, ⟨w.2, 32, none, none, none, none⟩)
          | none => (out, {})
        else whole m out l
      | [] => whole m out l
  | [] => (out, ⟨.c 0, 64, none, none, none, none⟩)

/-- The first `n` bits of a concatenation, and the others. -/
def low : List Slice → Nat → List Slice
  | [], _ => []
  | s :: r, n => if n = 0 then [] else if s.len ≤ n then s :: low r (n - s.len) else [{ s with len := n }]

def high : List Slice → Nat → List Slice
  | [], _ => []
  | s :: r, n => if n = 0 then s :: r else if s.len ≤ n then high r (n - s.len) else ⟨s.src, s.lo + n, s.len - n⟩ :: r

/-! Vector code that works on bytes bit by bit: four such bytes make a half. -/

def byteOf (m : Array Ent) : Stmt → Option Byte
  | .cat [s] => if s.len = 8 then (piece m s).map fun p => ⟨.and, p.1, p.2, p.1, p.2⟩ else none
  | .op o a b _ =>
    if bitwise o then
      match (Ent.ofAtom m false a).byte, (Ent.ofAtom m false b).byte with
      | some x, some y => if x = ⟨.and, x.a, x.i, x.a, x.i⟩ && y = ⟨.and, y.a, y.i, y.a, y.i⟩ then some ⟨o, x.a, x.i, y.a, y.i⟩ else none
      | _, _ => none
    else none
  | _ => none

def isByte (m : Array Ent) (x : Byte) (k : Nat) (s : Slice) : Bool :=
  s.lo = 0 && s.len = 8 && (Ent.ofAtom m false s.src).byte = some { x with i := x.i + k, j := x.j + k }

def fourBytes (m : Array Ent) (out : Out) : List Slice → Option (Out × Ent)
  | [s, t, u, v] => (Ent.ofAtom m false s.src).byte.bind fun x =>
    if bitwise x.o && x.i ≤ 32 && x.j ≤ 32 && isByte m x 0 s && isByte m x 8 t && isByte m x 16 u && isByte m x 24 v then
      let p := shifted out (x.a, x.i)
      let q := shifted p.1 (x.b, x.j)
      let r := emit q.1 (.op x.o p.2 q.2 (.c 0))
      some (r.1, ⟨r.2, 32, none, none, none, none⟩)
    else none
  | _ => none

def half (m : Array Ent) (out : Out) (l : List Slice) : Out × Ent := (fourBytes m out l).getD (narrowCat m out l)

def stepCat (m : Array Ent) (out : Out) (d : Nat) (l : List Slice) : Out × Ent :=
  if d ≤ 32 then let a := half m out (low l 32); (a.1, ⟨a.2.a, min a.2.k 32, none, none, none, none⟩)
  else if d = 33 then
    let a := half m out (low l 32)
    let b := half m a.1 (low (high l 32) 32)
    (b.1, ⟨a.2.a, min a.2.k 32, if 32 ≤ b.2.k then some b.2.a else none, none, none, none⟩)
  else whole m out l

def find (base : Nat) (l : List (Nat × Part)) (i : Nat) (p : Part) : Option Atom :=
  (l.idxOf? (i, p)).map fun j => .n (base + j)

/-- Word `i`, whose parts `l` are the nodes from `base` on. -/
def start (base : Nat) (l : List (Nat × Part)) (i : Nat) : Ent :=
  match find base l i .word, find base l i .lo with
  | some a, lo => ⟨a, 64, find base l i .hi, none, lo, find base l i .hi⟩
  | none, some a => ⟨a, 32, find base l i .hi, none, some a, find base l i .hi⟩
  | none, none => ⟨.c 0, 0, find base l i .hi, none, none, find base l i .hi⟩

/-- An atom that is the part. -/
def exact (m : Array Ent) (p : Part) : Atom → Option Atom
  | .c v => some (.c (p.get v))
  | .n i => let e := m.getD i {}
    match p with
    | .word => if e.k = 64 then some e.a else none
    | .lo => e.lo'
    | .hi => e.hi'

def made (m : Array Ent) (out : Out) (a : Atom) : Part → Option (Out × Atom)
  | .word => none
  | .lo => let e := Ent.ofAtom m false a; if 32 ≤ e.k then some (emit out (.op (.sext 32) e.a (.c 0) (.c 0))) else none
  | .hi =>
    let e := Ent.ofAtom m false a
    ((e.hi.map (·, 0)).orElse fun _ => piece m ⟨a, 32, 32⟩).map fun p =>
      let r := shifted out p
      emit r.1 (.op (.sext 32) r.2 (.c 0) (.c 0))

def result (m : Array Ent) (out : Out) (a : Atom) (p : Part) : Option (Out × Atom) :=
  ((exact m p a).map (out, ·)).orElse fun _ => made m out a p

def results (m : Array Ent) (as : List Atom) : List (Nat × Part) → Out → Option (Out × List Atom)
  | [], out => some (out, [])
  | e :: r, out => (result m out (as.getD e.1 (.c 0)) e.2).bind fun x =>
      (results m as r x.1).map fun y => (y.1, x.2 :: y.2)

def choose (m : Array Ent) (out : Out) (x : Atom) (alts : List Atom) (p : Part) : Out × Option Atom :=
  match exact m .word x, alts.mapM (exact m p) with
  | some i, some l => let r := emit out (.sel i l); (r.1, some r.2)
  | _, _ => (out, none)

def stepSel (m : Array Ent) (out : Out) (narrow : Bool) (x : Atom) (alts : List Atom) : Out × Ent :=
  if narrow then
    let l := choose m out x alts .lo
    let h := choose m l.1 x alts .hi
    (h.1, ⟨l.2.getD (.c 0), if l.2.isSome then 32 else 0, h.2, none, l.2, h.2⟩)
  else
    let w := choose m out x alts .word
    (w.1, ⟨w.2.getD (.c 0), if w.2.isSome then 64 else 0, none, none, none, none⟩)

/-- The parts that the functions take and give, by their numbers. -/
abbrev Sigs := List (Option (List (Nat × Part) × List (Nat × Part)))

/-- `need`: how many low bits of each node are used (33: both halves, apart); any values will do. -/
def step (sigs : Sigs) (need : Array Nat) (s : Out × Array Ent) (st : Stmt) : Out × Array Ent :=
  let d := need.getD s.2.size 64
  match st with
  | .op o a b c => 
    let r := if d = 0 then (s.1, {}) else if d = 33 && bitwise o then halves s.2 s.1 o a b else stepOp s.2 s.1 (d ≤ 32) o a b c
    (r.1, s.2.push { r.2 with byte := byteOf s.2 st, lo' := none, hi' := none })
  | .cat l =>
    let r := if d = 0 then (s.1, {}) else stepCat s.2 s.1 d l
    (r.1, s.2.push { r.2 with byte := byteOf s.2 st, lo' := none, hi' := none })
  | .sel x alts => let r := if d = 0 then (s.1, {}) else stepSel s.2 s.1 (d ≤ 33) x alts; (r.1, s.2.push { r.2 with byte := none })
  | .app f args k =>
    match (sigs.getD f none).bind fun g => (results s.2 args g.1 s.1).map (g.2, ·) with
    | some (o, r) => ((emit r.1 (.app f r.2 o.length)).1, s.2 ++ ((List.range k).map (start r.1.n o)).toArray)
    | none => (s.1, s.2 ++ Array.replicate k ({} : Ent))
  | .assert _ => s

def demand (sigs : Sigs) (f : Fn) (outs : List (Nat × Part)) : Array Nat := Id.run do
  let n := f.body.foldl (fun n s => n + s.width) f.nIn
  let want := fun (d : Array Nat) (a : Atom) (k : Nat) => match a with
    | .n i => d.modify i (fun x => if x = 33 && k ≤ 32 then 33 else max x k) | _ => d
  let mut d := Array.replicate n 0
  let bits := fun (p : Part) => match p with | .word => 64 | .lo => 32 | .hi => 33
  for (o, p) in outs do d := want d (f.outs.getD o (.c 0)) (bits p)
  let mut defs : Array (Option Stmt) := Array.replicate f.nIn none
  for s in f.body do defs := defs ++ Array.replicate s.width (some s)
  let bytes := fun (t : Slice) => match t.src with
    | .n j => match defs.getD j none with
      | some (.op o (.n x) (.n y) _) => match defs.getD x none, defs.getD y none with
        | some (.cat [u]), some (.cat [v]) => if bitwise o && t.len = 8 && u.len = 8 && v.len = 8 then [u, v] else []
        | _, _ => []
      | _ => []
    | _ => []
  let mut i := n
  for s in f.body.reverse do
    i := i - s.width
    let k' := d.getD i 0
    let k := if k' = 33 then 64 else k'
    if k = 0 && s.width = 1 then continue
    match s with
    | .cat l =>
      if k' ≤ 33 && (l.length = 4 || l.length = 8) && l.all (bytes · != []) then
        for t in l.flatMap bytes do d := want d t.src (if 32 ≤ t.lo then 33 else 32)
        continue
      let mut pos := 0
      for t in l do
        if pos < k then d := want d t.src (if 32 ≤ t.lo then 33 else let e := t.lo + min t.len (k - pos); if e = 33 then 34 else e)
        pos := pos + t.len
    | .op (.sext w) a _ _ => d := want d a (min k w)
    | .op .mul32s a b _ => d := want (want d a 32) b 32
    | .op o a b c => if ring o then d := want (want d a (if bitwise o then k' else k)) b (if bitwise o then k' else k) else d := want (want (want d a 64) b 64) c 64
    | .sel x alts => d := alts.foldl (want · · (if k' ≤ 33 then 33 else 64)) (want d x 64)
    | .app g args _ => if let some (l, _) := sigs.getD g none then for (j, p) in l do d := want d (args.getD j (.c 0)) (bits p)
    | .assert _ => pure ()
  pure d

/-- The function from the parts `ins` of the inputs to the parts `outs` of the results. -/
def liftFor (sigs : Sigs) (need : Array Nat) (f : Fn) (ins outs : List (Nat × Part)) : Option Fn :=
  let s := f.body.foldl (step sigs need) (⟨#[], ins.length⟩, ((List.range f.nIn).map (start 0 ins)).toArray)
  (results s.2 f.outs outs s.1).map fun r => ⟨ins.length, r.1.body.toList, r.2⟩

def liftWith (sigs : Sigs) (f : Fn) (ins outs : List (Nat × Part)) : Option Fn := liftFor sigs (demand sigs f outs) f ins outs

def lift (f : Fn) (ins outs : List (Nat × Part)) : Option Fn := liftWith [] f ins outs

/-- The functions of a table, each on the parts that `sigs` names for it. -/
def liftTable (sigs : Sigs) (t : List (Option Fn)) : List (Option Fn) :=
  t.zipIdx.map fun e => e.1.bind fun f => (sigs.getD e.2 none).bind fun g => liftWith sigs f g.1 g.2

end NistP.Arith.Lanes
