import Proof.Lanes.Small
/-!
# The first pass

It goes through the statements, keeps an entry for each live node and reports the facts it finds about anchors, the fields
that are treated as fresh variables with a known range. The commands come from a search that is not trusted.
-/
namespace PQ.Lanes
open Isa

def nmin (a b : Nat) : Nat := bif Nat.ble a b then a else b
def nmax (a b : Nat) : Nat := bif Nat.ble a b then b else a

def Ent.word (e : Ent) : Sl := e.slice 0 64 false
def Ent.nat (e : Ent) (w : Nat) : Val := (e.slice 0 w true).v

/-- The low bits of an operand, as a signed number. -/
def signedOf (a : Atom) (e : Ent) (w : Nat) : Val :=
  match a with
  | .c v => .const (bits v.toNat 0 w true)
  | .n i => e.signed 0 w (key i 0 w true)

def plain (id : Nat) (v : Val) (k top : Nat) (d : How) : Ent := .num id ⟨v, k, top⟩ 0 0 d .none

def Val.isConst (v : Val) : Bool := ieq v.lo v.hi

def product (id : Nat) (a b : Val) (ka kb : Nat) : Ent :=
  let k := nmin ka kb
  bif b.isConst then plain id (a.scale (centre b.lo k)) k 64 .none else
  bif a.isConst then plain id (b.scale (centre a.lo k)) k 64 .none else
    let lo := imin (imin (a.lo * b.lo) (a.lo * b.hi)) (imin (a.hi * b.lo) (a.hi * b.hi))
    let hi := imax (imax (a.lo * b.lo) (a.lo * b.hi)) (imax (a.hi * b.lo) (a.hi * b.hi))
    let v := Val.one (key id 0 64 true) lo hi
    bif Nat.beq k 64 && v.fitsS 64 then plain id v 64 64 (.mul a b 64)
    else plain id (.one (key id 0 k false) 0 (p2 k - 1)) k 64 (.mul a b k)

def less (id : Nat) (a b : Val) : Ent :=
  bif ile b.lo a.hi then
    bif ile b.hi a.lo then .cst 0 else
      let d := (a.sub b).tight
      bif ineg d.hi then .cst 1 else bif ineg d.lo then plain id (.one (key id 0 1 false) 0 1) 64 1 (.lt a b) else .cst 0
  else .cst 1

def isZero (id : Nat) (a : Val) : Ent :=
  bif ile 1 a.lo || ineg a.hi then .cst 0 else
  bif izero a.lo && izero a.hi then .cst 1 else plain id (.one (key id 0 1 false) 0 1) 64 1 (.eqz a)

/-- A number that is zero exactly when the entry is. -/
def Ent.test : Ent → Val
  | .bit id imm a b c =>
    bif Nat.beq imm 0x3c then (a.nat 64).sub (b.nat 64) else (Ent.bit id imm a b c).nat 64
  | e => e.nat 64

def choice (id : Nat) (c : Val) (ea eb : Ent) : Ent :=
  bif ile 1 c.lo then ea else bif izero c.hi then eb else
    let a := ea.word
    let b := eb.word
    let k := nmin a.k b.k
    let top := nmax a.top b.top
    let d := (a.v.sub b.v).tight
    bif ile c.hi 1 && d.isConst then
      let v := b.v.add (c.scale d.lo)
      plain id ⟨v.s, v.c, v.ts, imin a.v.lo b.v.lo, imax a.v.hi b.v.hi⟩ k top .none
    else
      let u := Val.one (key id 0 k false) (imin a.v.lo b.v.lo) (imax a.v.hi b.v.hi)
      bif u.fitsU k then plain id u k top (.mux c a.v b.v k) else
      bif u.fitsS k && Nat.blt 0 k then plain id (.one (key id 0 k true) u.lo u.hi) k top (.mux c a.v b.v k)
      else plain id (.one (key id 0 k false) 0 (p2 k - 1)) k top (.mux c a.v b.v k)

def Ent.lowKey (e : Ent) (i j : Nat) : Nat :=
  match e with
  | .num _ _ c k _ _ => bif Nat.beq c j then k else key i 0 j false
  | _ => key i 0 j false

def ones (e : Ent) : Nat → Val
  | 0 => .const 0
  | n + 1 => (e.slice n 1 true).v.add (ones e n)

def opEnt (id : Nat) (o : Op) (a b : Atom) (ea eb ec : Ent) : Ent :=
  match o with
  | .add => let x := ea.word; let y := eb.word; plain id (x.v.add y.v) (nmin x.k y.k) 64 .none
  | .sub => let x := ea.word; let y := eb.word; plain id (x.v.sub y.v) (nmin x.k y.k) 64 .none
  | .sbb => let x := ea.word; let y := eb.word; plain id ((x.v.sub y.v).sub (ec.nat 1)) (nmin x.k y.k) 64 .none
  | .mul => let x := ea.word; let y := eb.word; product id x.v y.v x.k y.k
  | .mul32s => product id (signedOf a ea 32) (signedOf b eb 32) 64 64
  | .mul32u => product id (ea.nat 32) (eb.nat 32) 64 64
  | .sext w => bif Nat.blt 0 w && Nat.ble w 64 then plain id (signedOf a ea w) 64 64 .none else .any id
  | .sar =>
    match a, b with
    | .n i, .c j =>
      bif Nat.blt 0 j.toNat && Nat.blt j.toNat 64 then
        plain id ((signedOf a ea 64).floor j.toNat (ea.lowKey i j.toNat)) 64 64 .none else .any id
    | _, _ => .any id
  | .shr => plain id (.one (key id 0 64 false) 0 (ea.nat 64).hi) 64 64 (.shr (ea.nat 64) (eb.nat 64))
  | .lts => less id (signedOf a ea 64) (signedOf b eb 64)
  | .ltu => less id (ea.nat 64) (eb.nat 64)
  | .borrow w => bif Nat.ble w 64 then less id (ea.nat w) ((eb.nat w).add (ec.nat 1)) else .any id
  | .eqz => isZero id ea.test
  | .mux => choice id (ea.nat 64) eb ec
  | .and => .bit id 0xc0 ea eb (.cst 0)
  | .or => .bit id 0xfc ea eb (.cst 0)
  | .xor => .bit id 0x3c ea eb (.cst 0)
  | .tern imm => .bit id imm ea eb ec
  | .popcnt => plain id (ones ea ea.word.top) 64 64 .none
  | _ => .any id

/-- The entry of an atom. -/
def fetch (t : Slots) (a : Atom) (p : Path) : Ent :=
  match a with
  | .c v => .cst v.toNat
  | .n i => p.get i t

/-- The pieces of a concatenation that fit into the `room` that is left of the word. -/
def catEnt (t : Slots) : List Slice → List Path → Nat → Option Ent
  | [], _, _ => some .nil
  | s :: r, p :: ps, room =>
    bif Nat.ble s.len room && Nat.ble (Nat.add s.lo s.len) 64 then
      match catEnt t r ps (Nat.sub room s.len) with
      | some e => some (.cons (fetch t s.src p) s.lo s.len e)
      | none => none
    else none
  | _ :: _, [], _ => none

def constants : List Atom → Option (List Nat)
  | [] => some []
  | .c v :: r => (constants r).map (v.toNat :: ·)
  | _ => none

/-- What is done with a new entry. -/
inductive Mode where
  | keep
  | number                       -- a concatenation or bitwise operation is read as one number
  | anchor (len : Nat) (sg : Bool)
  | product
  | parts (l : List Nat)         -- fields of these lengths are read separately
  | tight (exact : Bool)         -- as number, with the range that the terms give
  deriving Repr, Inhabited

/-- The node's low bits become an anchor. -/
def anchored (id : Nat) (e : Ent) (len : Nat) (sg : Bool) (out : List Found) : Ent × List Found :=
  let v := (e.field id 0 len sg).tight
  let s := e.word
  let whole := bif sg then s.v.fitsS len else s.v.fitsU len
  (.num id ⟨.one (key id 0 len sg) v.lo v.hi, bif whole && Nat.ble len s.k then s.k else len, s.top⟩ 0 0 (.lin s.v s.k) .none,
    .val (key id 0 len sg) v :: out)

/-- The product fits into a signed word. -/
def Val.fits (a b : Val) : Bool :=
  (Val.one 0 (imin (imin (a.lo * b.lo) (a.lo * b.hi)) (imin (a.hi * b.lo) (a.hi * b.hi)))
    (imax (imax (a.lo * b.lo) (a.lo * b.hi)) (imax (a.hi * b.lo) (a.hi * b.hi)))).fitsS 64

def chop (e : Ent) : List Nat → Nat → Ent
  | [] => fun lo => .cons e lo (Nat.sub 64 lo) .nil
  | n :: r => fun lo => bif Nat.ble (Nat.add lo n) 64 then .cons e lo n (chop e r (Nat.add lo n)) else .cons e lo (Nat.sub 64 lo) .nil

def settle (id : Nat) (e : Ent) (m : Mode) (out : List Found) : Option (Ent × List Found) :=
  match m with
  | .keep => some (e, out)
  | .number => some (.num id e.word 0 0 .none .none, out)
  | .parts l => some (chop e l 0, out)
  | .tight ex => let s := e.slice 0 64 ex; some (.num id ⟨s.v.tight, s.k, s.top⟩ 0 0 .none .none, out)
  | .anchor len sg => bif Nat.blt 0 len && Nat.ble len 64 then some (anchored id e len sg out) else none
  | .product =>
    match e with
    | .num i ⟨v, k, top⟩ c l (.mul a b j) z =>
      bif Nat.beq j 64 && a.fits b then
        some (.num i ⟨v, k, top⟩ c l (.mul a b j) z, .mul (key id 0 64 true) a b :: out) else none
    | _ => none

/-- A multiple of `2^j`: `c` times the difference of the form of a field and its anchor. -/
structure Subst where
  p : Path
  id : Nat
  lo : Nat
  w : Nat
  sg : Bool
  c : Int
  deriving Repr, Inhabited

def Subst.val (t : Slots) (j : Nat) (u : Subst) : Option Val :=
  let s := (u.p.get u.id t).slice u.lo u.w false
  bif Nat.ble (Nat.add u.lo u.w) 64 && even u.c (Nat.sub j (nmin u.w s.k)) then
    some ((s.v.sub (.one (key u.id u.lo u.w u.sg) (-p2 64) (p2 64))).scale u.c) else none

/-- `2^j` divides the value. -/
def multiple (t : Slots) (j : Nat) : List Subst → Val → Bool
  | [], d => (d.ts.low (Nat.add d.s j)).isNil && even d.c (Nat.add d.s j)
  | u :: r, d =>
    match u.val t j with
    | some x => multiple t j r (d.add x)
    | none => false

def rangeOf (i : Nat) : List Words → Nat → Ent
  | [], _ => .any i
  | w :: r, j => bif Nat.blt j w.count then (bif Nat.blt 0 w.width then .inp i w.width w.signed w.lo w.hi else .any i)
      else rangeOf i r (Nat.sub j w.count)

inductive Cmd where
  | op (a b c dst : Path) (m : Mode)         -- the next statement is an operation
  | many (ps : List Path) (dst : Path) (m : Mode)   -- a concatenation, a selection or an assertion
  | skip
  | input (i : Nat) (dst : Path)
  | anchor (p : Path) (id len : Nat) (sg : Bool)
  | emit (p : Path) (id lo len : Nat) (sg : Bool)
  | zeroLow (p : Path) (id j : Nat) (us : List Subst)
  | sameLow (p : Path) (id j : Nat) (p' : Path) (id' : Nat) (us : List Subst)
  | twist (p : Path) (id lo len : Nat) (sg : Bool) (j : Nat) (c : Int) (p' : Path) (id' lo' len' : Nat) (sg' : Bool) (us : List Subst)
  | keyLow (p : Path) (id j id' lo n : Nat) (us : List Subst)   -- the low j bits are zeros and then a field of n bits
  | copy (p : Path) (id : Nat) (p' : Path) (id' : Nat) (before : Bool)   -- the two nodes are equal
  | forget (p : Path) (id len : Nat)   -- all that is kept of the node is that it has len bits
  | emitLow (p : Path) (id lo len : Nat)
  | assume (p : Path) (id n : Nat) (m : Int)   -- the value is m times sum number n of the premise, plus a constant
  | carve (p : Path) (id z n w : Nat)        -- z zeros, then n bits, which are read in pieces of w bits from now on
  | track (a b c dst : Path) (t : Nat)       -- an operation, and when its result is small
  | ext (c : Ext)
  | prune (k : Keep)
  deriving Repr, Inhabited

structure State where
  next : Nat
  rest : List Stmt
  slots : Slots
  out : List Found
  deriving Repr, Inhabited

def State.put (S : State) (r : List Stmt) (dst : Path) (m : Mode) (e : Ent) : Option State :=
  match settle S.next e m S.out with
  | some x => some ⟨Nat.succ S.next, r, dst.set S.next x.1 S.slots, x.2⟩
  | none => none

def withLow (e : Ent) (j k : Nat) : Ent :=
  match e with
  | .num id s _ _ d z => .num id s j k d z
  | e => e

def withZero (id : Nat) (e : Ent) (z : Zero) : Ent :=
  match e with
  | .num i s j k d _ => .num i s j k d z
  | e => .num id e.word 0 0 .none z

/-- The linear form of a node, or the one that it had before it became an anchor. -/
def Ent.form (e : Ent) (before : Bool) : Val × Nat :=
  match before, e with
  | true, .num _ _ _ _ (.lin v k) _ => (v, k)
  | _, e => (e.word.v, e.word.k)

def fieldOk (lo len : Nat) : Bool := Nat.blt 0 len && Nat.ble (Nat.add lo len) 64

/-- What the first pass uses of the claim. -/
structure Given where
  nIn : Nat
  words : List Words
  within : List (List (Int × Field) × Int × Int)
  small : List (List Step)
  lemmas : List Lemma

def sumVal (nIn : Nat) (lo hi : Int) : List (Int × Field) → Ts → Option Val
  | [], ts => some ⟨0, 0, ts, lo, hi⟩
  | (c, f) :: r, ts =>
    bif Nat.blt f.word nIn && fieldOk f.lo f.len then
      sumVal nIn lo hi r (ts.add (.cons c (key f.word f.lo f.len f.signed) (-p2 64) (p2 64) .nil)) else none

/-- The range of `v`, which is `a` plus a constant. -/
def narrow (e : Ent) (a : Val) : Option Ent :=
  match e with
  | .num id ⟨v, k, top⟩ c l d z =>
    let r := (v.sub a).tight
    bif r.isConst then some (.num id ⟨⟨v.s, v.c, v.ts, imax v.lo (a.lo + r.lo), imin v.hi (a.hi + r.lo)⟩, k, top⟩ c l d z) else none
  | _ => none

def Cmd.run (G : Given) (S : State) : Cmd → Option State
  | .op pa pb pc dst m =>
    match S.rest with
    | .op o a b c :: r => S.put r dst m (opEnt S.next o a b (fetch S.slots a pa) (fetch S.slots b pb) (fetch S.slots c pc))
    | _ => none
  | .many ps dst m =>
    match S.rest with
    | .cat l :: r =>
      match catEnt S.slots l ps 64 with
      | some e => S.put r dst m e
      | none => none
    | .sel x alts :: r =>
      match constants alts, ps with
      | some t, p :: _ => S.put r dst m (plain S.next (.one (key S.next 0 64 false) 0 (p2 64 - 1)) 64 64 (.pick ((fetch S.slots x p).nat 64) t))
      | _, _ => none
    | .assert a :: r =>
      match ps with
      | p :: _ => bif ile 1 ((fetch S.slots a p).nat 64).lo then some ⟨S.next, r, S.slots, S.out⟩ else none
      | _ => none
    | _ => none
  | .skip =>
    match S.rest with
    | .op .. :: r | .cat _ :: r | .sel .. :: r => some ⟨Nat.succ S.next, r, S.slots, S.out⟩
    | _ => none
  | .input i dst => bif Nat.blt i G.nIn then some ⟨S.next, S.rest, dst.set i (rangeOf i G.words i) S.slots, S.out⟩ else none
  | .anchor p id len sg =>
    match settle id (p.get id S.slots) (.anchor len sg) S.out with
    | some x => some ⟨S.next, S.rest, p.set id x.1 S.slots, x.2⟩
    | none => none
  | .emit p id lo len sg =>
    bif fieldOk lo len then
      some ⟨S.next, S.rest, S.slots, .val (key id lo len sg) ((p.get id S.slots).field id lo len sg).tight :: S.out⟩ else none
  | .zeroLow p id j us =>
    let e := p.get id S.slots
    bif Nat.ble j e.word.k && multiple S.slots j us e.word.v then
      some ⟨S.next, S.rest, p.set id (withLow e j 0) S.slots, S.out⟩ else none
  | .sameLow p id j p' id' us =>
    let e := p.get id S.slots
    let f := p'.get id' S.slots
    bif Nat.ble j e.word.k && Nat.ble j f.word.k && Nat.ble j 64 && multiple S.slots j us (e.word.v.sub f.word.v) then
      some ⟨S.next, S.rest, p.set id (withLow e j (f.lowKey id' j)) S.slots, S.out⟩ else none
  | .twist p id lo len sg j c p' id' lo' len' sg' us =>
    bif fieldOk lo len && fieldOk lo' len' && multiple S.slots j us
        (((p.get id S.slots).field id lo len sg).sub (((p'.get id' S.slots).field id' lo' len' sg').scale c)) then
      some ⟨S.next, S.rest, S.slots, .twist (key id lo len sg) j c (key id' lo' len' sg') :: S.out⟩ else none
  | .keyLow p id j id' lo n us =>
    let e := p.get id S.slots
    bif Nat.ble j e.word.k && Nat.ble n j && Nat.ble (Nat.add lo n) 64 &&
        multiple S.slots j us (e.word.v.sub ((Val.one (key id' lo n false) 0 (p2 n - 1)).scale (p2 (Nat.sub j n)))) then
      some ⟨S.next, S.rest, p.set id (withLow e j (key id' lo n false)) S.slots, S.out⟩ else none
  | .copy p id p' id' b =>
    let e := (p.get id S.slots).word
    let f := p'.get id' S.slots
    bif Nat.ble 64 e.k && Nat.ble 64 (f.form b).2 && multiple S.slots 64 [] (e.v.sub (f.form b).1) then
      some ⟨S.next, S.rest, p.set id f S.slots, S.out⟩ else none
  | .forget p id len =>
    bif Nat.ble (p.get id S.slots).word.top len && Nat.ble len 64 then
      some ⟨S.next, S.rest, p.set id (plain id (.one (key id 0 len false) 0 (p2 len - 1)) 64 len .none) S.slots, S.out⟩ else none
  | .emitLow p id lo len =>
    let s := (p.get id S.slots).slice lo len false
    bif fieldOk lo len then some ⟨S.next, S.rest, S.slots, .low (key id lo len false) (nmin s.k len) s.v :: S.out⟩ else none
  | .assume p id n m =>
    match G.within[n]? with
    | some w =>
      match (sumVal G.nIn w.2.1 w.2.2 w.1 .nil).bind fun a => narrow (p.get id S.slots) (a.scale m) with
      | some e => some ⟨S.next, S.rest, p.set id e S.slots, S.out⟩
      | none => none
    | none => none
  | .carve p id z n w =>
    let v := ((p.get id S.slots).slice 0 64 true).v
    let e := Ent.cons (.cst 0) 0 z (.cons (.inp id w false 0 (p2 w - 1)) z n .nil)
    let k := key id z w false
    bif Nat.blt 0 w && Nat.ble (Nat.add z n) 64 && Nat.ble (Nat.add z w) 64 && v.fitsU (Nat.add z n) && multiple S.slots z [] v then
      some ⟨S.next, S.rest, p.set id e S.slots,
        .val k (((v.sub (e.slice 0 64 true).v).add ((Val.one k 0 (p2 w - 1)).scale (p2 z))).over z (.const 0)).tight :: S.out⟩
    else none
  | .track pa pb pc dst t =>
    match S.rest with
    | .op o a b c :: r =>
      let ea := fetch S.slots a pa
      let eb := fetch S.slots b pb
      let ec := fetch S.slots c pc
      S.put r dst .keep (withZero S.next (opEnt S.next o a b ea eb ec) (zeroOf o ea eb ec t))
    | _ => none
  | .ext c =>
    match c.run G.small G.lemmas S.slots S.out with
    | some x => some ⟨S.next, S.rest, x.1, x.2⟩
    | none => none
  | .prune k => some ⟨S.next, S.rest, k.prune S.slots, S.out⟩

def runCmds (G : Given) : List Cmd → State → Option State
  | [], S => some S
  | c :: r, S =>
    match c.run G S with
    | some S => runCmds G r S
    | none => none

end PQ.Lanes
