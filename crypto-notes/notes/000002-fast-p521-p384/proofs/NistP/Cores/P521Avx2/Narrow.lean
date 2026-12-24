import NistP.Word.Norm
/-!
# Values of 32 bits as nodes of their own

Vector code keeps two signed 32-bit limbs in a word.  `narrow` rewrites a word function so that arithmetic on
such halves goes from node to node without the cuts to 32 bits in between, and so that a chain of choices by bits
of an index becomes one `sel`.  The function that is computed stays the same (`NarrowSound.lean`).
-/
namespace NistP.Halves
open Isa Isa.Sym

/-- The alternative whose number is the concatenation `idx`. -/
structure Pick where
  idx : List Slice
  alts : List Atom
  deriving DecidableEq, Inhabited

/-- What is known of a node of the old function, by atoms of the new one. -/
structure Info where
  full : Atom                       -- the same word
  lo : Option Atom := none          -- the same low half
  hi : Option Atom := none          -- its low half is the high half of the node
  cat : Option (List Slice) := none
  pl : Option Pick := none          -- the same low half
  ph : Option Pick := none          -- as `hi`
  short : Bool := false             -- these two only steer the rewriting
  packed : Bool := false
  deriving Inhabited

abbrev Env := Trie Info

def info (e : Env) : Atom → Info
  | .c v => { full := .c v, hi := some (.c (v.sshiftRight 32)), short := Nat.blt v.toNat 4294967296 }
  | .n i => (e.get i).getD { full := .c 0 }

def Info.low (x : Info) : Atom := x.lo.getD x.full

def bits : List Slice → Nat
  | [] => 0
  | s :: r => s.len + bits r

def slice (e : Env) (s : Slice) : Slice :=
  let x := info e s.src
  bif Nat.ble (s.lo + s.len) 32 then ⟨x.low, s.lo, s.len⟩ else
  match x.hi with
  | some h => bif Nat.ble 32 s.lo && Nat.ble (s.lo + s.len) 64 then ⟨h, s.lo - 32, s.len⟩ else ⟨x.full, s.lo, s.len⟩
  | none => ⟨x.full, s.lo, s.len⟩

def cutAt32 : List Slice → Nat → Bool
  | [], _ => false
  | s :: r, k => Nat.beq (k + s.len) 32 && !r.isEmpty || cutAt32 r (k + s.len)

/-- The word is 0 or not as this bit is. -/
def oneBit : Option (List Slice) → Option (Nat × Slice)
  | some [⟨.n y, p, 1⟩] => some (0, ⟨.n y, p, 1⟩)
  | some [⟨.c v, 0, z⟩, ⟨.n y, p, 1⟩] => bif Nat.beq v.toNat 0 && Nat.blt z 64 then some (z, ⟨.n y, p, 1⟩) else none
  | _ => none

def isOdd : Option (List Slice) → Bool
  | some (⟨.c v, 0, z⟩ :: _) => Nat.blt 0 z && v.getLsbD 0
  | _ => false

def join (s : Slice) : Option Pick → Option Pick → Option Pick
  | some a, some b => if a.idx = b.idx ∧ bits a.idx < 63 then some ⟨a.idx ++ [s], a.alts ++ b.alts⟩ else none
  | _, _ => none

def allHi : List Info → Option (List Atom)
  | [] => some []
  | x :: r =>
    match x.hi, allHi r with
    | some h, some t => some (h :: t)
    | _, _ => none

def nodes (j : Nat) : Nat → List Atom
  | 0 => []
  | k + 1 => .n j :: nodes (j + 1) k

def neg (a : Atom) : Stmt := .op .sub (.c 0) a (.c 0)

/-- A statement followed by a choice, which stands for its low half. -/
def withPick (s : Stmt) (j : Nat) (p : Pick) : List Stmt × Info :=
  ([s, .cat p.idx, .sel (.n (j + 1)) p.alts], { full := .n j, lo := some (.n (j + 2)), pl := some p, short := true })

def addSub (o : Op) (on : Bool) (j : Nat) (a b : Info) : List Stmt × Info :=
  ([.op o a.full b.full (.c 0), .op o a.low b.low (.c 0)],
    { full := .n j, short := a.short && b.short,
      lo := bif on && a.short && b.short && (a.lo.isSome || b.lo.isSome) then some (.n (j + 1)) else none })

def bitwise (o : Op) (on : Bool) (j : Nat) (a b : Info) : List Stmt × Info :=
  match a.hi, b.hi with
  | some x, some y =>
    bif on && (a.packed || b.packed) then
      ([.op o a.full b.full (.c 0), .op o a.low b.low (.c 0), .op o x y (.c 0)],
        { full := .n j, lo := some (.n (j + 1)), hi := some (.n (j + 2)), packed := true })
    else ([.op o a.full b.full (.c 0)], { full := .n j })
  | _, _ => ([.op o a.full b.full (.c 0)], { full := .n j })

def stepOp (on : Bool) (j : Nat) (o : Op) (a b c : Info) : List Stmt × Info :=
  match o with
  | .sext 32 => ([.op (.sext 32) a.low (.c 0) (.c 0)], { full := .n j, lo := some a.low, pl := a.pl, short := true })
  | .mul32u => ([.op .mul32u a.low b.low (.c 0)], { full := .n j })
  | .mul32s => ([.op .mul32s a.low b.low (.c 0)], { full := .n j })
  | .add => addSub .add on j a b
  | .sub =>
    match a.full, b.pl with
    | .c v, some p =>
      bif Nat.beq v.toNat 0 then
        ([neg b.full, neg b.low] ++ p.alts.map neg,
          { full := .n j, lo := some (.n (j + 1)), short := true, pl := some ⟨p.idx, nodes (j + 2) p.alts.length⟩ })
      else addSub .sub on j a b
    | _, _ => addSub .sub on j a b
  | .and => bitwise .and on j a b
  | .or => bitwise .or on j a b
  | .xor => bitwise .xor on j a b
  | .shr =>
    match oneBit b.cat with
    | some (5, s) =>
      match join s a.pl a.ph with
      | some p => withPick (.op .shr a.full b.full (.c 0)) j p
      | none => ([.op .shr a.full b.full (.c 0)], { full := .n j })
    | _ => ([.op .shr a.full b.full (.c 0)], { full := .n j })
  | .mux =>
    bif isOdd a.cat then ([], b) else
    match (oneBit a.cat).bind fun s => join s.2 c.pl b.pl with
    | some p => withPick (.op .mux a.full b.full c.full) j p
    | none =>
      ([.op .mux a.full b.full c.full, .op .mux a.full b.low c.low],
        { full := .n j, short := b.short && c.short, lo := bif on && b.short && c.short then some (.n (j + 1)) else none })
  | o => ([.op o a.full b.full c.full], { full := .n j })

/-- A left shift by less than 16 that is cut at 32 bits, without the cut.  Longer ones move digits, which keep it. -/
def uncut (on : Bool) : List Slice → Option (List Slice)
  | ⟨.c v, 0, k⟩ :: ⟨x, 0, m⟩ :: _ =>
    bif on && Nat.beq v.toNat 0 && Nat.beq (k + m) 32 && (Nat.blt 0 k && Nat.blt k 16) then some [⟨.c 0, 0, k⟩, ⟨x, 0, 64 - k⟩] else none
  | _ => none

/-- A cut of 32 bits from inside a word, as a signed shift. -/
def shifted (on : Bool) : List Slice → Option Stmt
  | [⟨x, k, 32⟩] => bif on && Nat.blt 0 k && Nat.ble k 32 then some (.op .sar x (.c (BitVec.ofNat 64 k)) (.c 0)) else none
  | _ => none

def catLo (on : Bool) (j : Nat) : List Slice → Option Atom
  | ⟨x, 0, 32⟩ :: _ => some x
  | l => bif Nat.ble (bits l) 32 && (uncut on l).isNone && (shifted on l).isNone then none else some (.n (j + 1))

def catHi (j : Nat) : List Slice → Option Atom
  | [⟨_, _, 32⟩, ⟨y, 0, 32⟩] => some y
  | _ => some (.n (j + 2))

def catPick (e : Env) : List Slice → Option Pick
  | ⟨x, 0, 32⟩ :: _ => (info e x).pl
  | _ => none

def stepCat (on : Bool) (e : Env) (j : Nat) (l : List Slice) : List Stmt × Info :=
  let t := l.map (slice e)
  ([.cat t, (shifted on t).getD (.cat ((uncut on t).getD (fit t 32))), .cat (Sym.skip t 32)],
    { full := .n j, lo := catLo on j t, hi := catHi j t, cat := some t, pl := catPick e l,
      short := Nat.ble (bits t) 32, packed := cutAt32 t 0 })

def stepSel (on : Bool) (j : Nat) (x : Info) (alts : List Info) : List Stmt × Info :=
  match x.cat, allHi alts with
  | some l, some h =>
    bif on && Nat.blt (bits l) 63 && Nat.beq alts.length (2 ^ bits l) then
      ([.sel x.full (alts.map (·.full))], { full := .n j, pl := some ⟨l, alts.map (·.low)⟩, ph := some ⟨l, h⟩ })
    else ([.sel x.full (alts.map (·.full))], { full := .n j })
  | _, _ => ([.sel x.full (alts.map (·.full))], { full := .n j })

def setRun (e : Env) : Nat → Nat → Nat → Env
  | _, _, 0 => e
  | i, j, k + 1 => setRun (e.set i { full := .n j }) (i + 1) (j + 1) k

def width : List Stmt → Nat
  | [] => 0
  | s :: r => s.width + width r

/-- Twice a cut of 31 bits from inside a word: a signed shift and a sum. -/
def downUp (on : Bool) (e : Env) (j : Nat) : List Slice → Option (List Stmt × Info)
  | [⟨.c v, 0, 1⟩, ⟨x, n, 31⟩] =>
    bif on && Nat.beq v.toNat 0 && Nat.blt 0 n && Nat.ble n 32 then
      some ([.cat [⟨.c 0, 0, 1⟩, ⟨(info e x).full, n, 31⟩], .op .sar (info e x).full (.c (BitVec.ofNat 64 n)) (.c 0),
          .op .add (.n (j + 1)) (.n (j + 1)) (.c 0)], { full := .n j, lo := some (.n (j + 2)), short := true })
    else none
  | _ => none

def step (on : Bool) (e : Env) (i j : Nat) : Stmt → List Stmt × Env
  | .op o a b c => let r := stepOp on j o (info e a) (info e b) (info e c); (r.1, e.set i r.2)
  | .cat l => let r := (downUp on e j l).getD (stepCat on e j l); (r.1, e.set i r.2)
  | .sel x alts => let r := stepSel on j (info e x) (alts.map (info e)); (r.1, e.set i r.2)
  | .app f args k => ([.app f (args.map fun a => (info e a).full) k], setRun e i j k)
  | .assert _ => ([], e)

/-- The new statements are collected newest block first. -/
def body (on : Bool) : List Stmt → Env → Nat → Nat → List (List Stmt) → List (List Stmt) × Env
  | [], e, _, _, acc => (acc, e)
  | s :: r, e, i, j, acc => let t := step on e i j s; body on r t.2 (i + s.width) (j + width t.1) (t.1 :: acc)

/-- Without `on`, only cuts of sign extensions and of concatenations are rewritten. -/
def narrow (on : Bool) (f : Fn) : Option Fn :=
  let r := body on f.body (setRun .nil 0 0 f.nIn) f.nIn f.nIn []
  let b := r.1.reverse.flatten
  bif wfBody f.nIn f.body && wfBody f.nIn b && (f.outs.all (·.lt (f.nIn + width f.body))) then
    some ⟨f.nIn, b, f.outs.map fun a => (info r.2 a).full⟩ else none

/-! ## A word spread over two halves

`x + 7 * (x with its low 29 bits cleared)` moves the bits from 29 on up by three places; seven times may be eight times less once. -/

inductive Mark where
  | cat (l : List Slice)       -- this concatenation
  | seven (l : List Slice)     -- seven times it
  | spread
  | plus (l : List Slice)      -- a word with these bits, plus eight times its upper part
  deriving DecidableEq, Inhabited

def mark (m : Trie Mark) : Atom → Option Mark
  | .n k => m.get k
  | .c _ => none

def slicesOf (m : Trie Mark) (a : Atom) : List Slice :=
  match mark m a with
  | some (.cat l) => fit l 64
  | _ => whole a

def upper (l : List Slice) : List Slice := norm (zeros 29 :: Sym.skip l 29)

def eight (l : List Slice) : List Slice := norm (zeros 32 :: fit (Sym.skip l 29) 32)

def spreadOf (l : List Slice) : Stmt := .cat (fit l 29 ++ zeros 3 :: fit (Sym.skip l 29) 32)

def spreadStmt (m : Trie Mark) (s : Stmt) : Stmt × Option Mark :=
  match s with
  | .cat l => (s, some (.cat l))
  | .op .mul a (.c v) _ =>
    match mark m a with
    | some (.cat l) => (s, if v = 7 then some (.seven l) else none)
    | _ => (s, none)
  | .op .add a b _ =>
    if mark m b = some (.seven (upper (slicesOf m a))) then (spreadOf (slicesOf m a), some .spread)
    else if mark m a = some (.seven (upper (slicesOf m b))) then (spreadOf (slicesOf m b), some .spread)
    else if a = b ∧ mark m a = some .spread then (.cat [⟨.c 0, 0, 1⟩, ⟨a, 0, 63⟩], none)
    else if mark m b = some (.cat (eight (slicesOf m a))) then (s, some (.plus (slicesOf m a)))
    else if mark m a = some (.cat (eight (slicesOf m b))) then (s, some (.plus (slicesOf m b)))
    else (s, none)
  | .op .sub a b _ =>
    match mark m a with
    | some (.plus l) => if mark m b = some (.cat (upper l)) then (spreadOf l, some .spread) else (s, none)
    | _ => (s, none)
  | _ => (s, none)

def spreadBody : List Stmt → Trie Mark → Nat → List Stmt → List Stmt
  | [], _, _, acc => acc.reverse
  | s :: r, m, i, acc =>
    let t := spreadStmt m s
    spreadBody r (match t.2 with | some k => m.set i k | none => m) (i + s.width) (t.1 :: acc)

def spread (f : Fn) : Option Fn :=
  let b := spreadBody f.body .nil f.nIn []
  bif wfBody f.nIn f.body && wfBody f.nIn b && (f.outs.all (·.lt (f.nIn + width f.body))) then
    some ⟨f.nIn, b, f.outs⟩ else none

/-! ## Functions on halves

A list of numbers says for each word whether it is taken whole (0), as two signed (1) or two unsigned halves (2). -/

/-- Statements that make words of inputs from `i` on; new nodes from `j` on. -/
def pack : List Nat → Nat → Nat → List Stmt × List Atom
  | [], _, _ => ([], [])
  | 0 :: r, i, j => let t := pack r (i + 1) j; (t.1, .n i :: t.2)
  | _ :: r, i, j => let t := pack r (i + 2) (j + 1); (.cat [⟨.n i, 0, 32⟩, ⟨.n (i + 1), 0, 32⟩] :: t.1, .n j :: t.2)

def unpack : List Nat → Nat → Nat → List Stmt × List Atom
  | [], _, _ => ([], [])
  | 0 :: r, i, j => let t := unpack r (i + 1) j; (t.1, .n i :: t.2)
  | 1 :: r, i, j =>
    let t := unpack r (i + 1) (j + 3)
    (.op (.sext 32) (.n i) (.c 0) (.c 0) :: .cat [⟨.n i, 32, 32⟩] :: .op (.sext 32) (.n (j + 1)) (.c 0) (.c 0) :: t.1,
      .n j :: .n (j + 2) :: t.2)
  | _ :: r, i, j =>
    let t := unpack r (i + 1) (j + 2)
    (.cat [⟨.n i, 0, 32⟩] :: .cat [⟨.n i, 32, 32⟩] :: t.1, .n j :: .n (j + 1) :: t.2)

def halves (l : List Nat) : Nat := 2 * l.length - l.count 0

/-- Function number `f` with some inputs and results as halves. -/
def onHalves (f : Nat) (si so : List Nat) : Fn :=
  let n := halves si
  let p := pack si 0 n
  let j := n + p.1.length
  let u := unpack so j (j + so.length)
  ⟨n, p.1 ++ .app f p.2 so.length :: u.1, u.2⟩

/-- The way back: function number `g` on halves, applied to words. -/
def onWords (g : Nat) (si so : List Nat) : Fn :=
  let n := si.length
  let u := unpack si 0 n
  let j := n + u.1.length
  let p := pack so j (j + halves so)
  ⟨n, u.1 ++ .app g u.2 (halves so) :: p.1, p.2⟩

def justCall (f n k : Nat) : Fn := ⟨n, [.app f (nodes 0 n) k], nodes n k⟩

open NistP.Word

/-- Calls of `t` inlined, narrowed, simplified. -/
def clean (on : Bool) (t : Trie Fn) (d : Nat) (f : Fn) : Option Fn :=
  ((((flatten t d f).bind spread).bind (flatten .nil 0)).bind (narrow on)).bind (flatten .nil 0)

/-- `onWords g` of `g = onHalves f` is `f`. -/
def roundTrip (f g : Nat) (si so : List Nat) : Bool :=
  match clean false (Trie.nil.set g (onHalves f si so)) 1 (onWords g si so) with
  | some h => sameFn .nil 0 h (justCall f si.length so.length)
  | none => false

end NistP.Halves
