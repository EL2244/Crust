import NistP.Word.Norm
/-!
# All cases of a table lookup at once

A function is run for all listed values of some input bits together.  A value is one large number with a lane for
each case.  A lane has `K + 3` words of 64 bits, its planes: what is known of bit `i` of the value stands at bit
`i` of each plane.  Plane 1 says that nothing is known.  Otherwise the bit is that of plane 0, added modulo 2, if
plane 2 says so, to the input bit whose number (64 times the input, plus the place) the other planes spell.
Nodes are evaluated when they are needed, and only for the bits that are needed.  The proofs are in `LanesSound.lean`.
-/
namespace NistP.Word.Lanes
open Isa Isa.Sym

/-- `k a`, with `a` evaluated first (for the kernel). -/
@[inline] def force {α : Type} (a : Nat) (k : Nat → α) : α :=
  match Nat.succ a with
  | 0 => k a
  | m + 1 => k m

/-- A one at every multiple of `w` below `w n`. -/
def rep (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + 2 ^ w * rep w n

/-- The numbers `f c` at the places `w c`. -/
def pack (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => force (pack w f c) fun r => r ||| (f c % 2 ^ w) <<< (w * c)

def ones : Nat := 18446744073709551615
def top : Nat := 18446744073709551616

/-- The measures of the lanes. -/
structure Shape where
  K : Nat
  n : Nat
  w : Nat          -- 64 (K + 3)
  starts : Nat     -- rep w n
  planes : Nat     -- rep 64 (K + 3)
  words : Nat      -- planes * starts
  full : Nat       -- 2 ^ w - 1
  first : Nat      -- ones * starts

def Shape.of (K n : Nat) : Shape :=
  force (64 * (K + 3)) fun w => force (rep w n) fun s => force (rep 64 (K + 3)) fun p => force (p * s) fun a =>
    force (2 ^ w - 1) fun f => force (ones * s) fun z => ⟨K, n, w, s, p, a, f, z⟩

namespace Shape
variable (S : Shape)

def lane (X c : Nat) : Nat := (X >>> (S.w * c)) % 2 ^ S.w
def const (v : Nat) : Nat := v * S.starts
def unknown : Nat := S.first <<< 64
/-- The bits of plane 0 in all planes. -/
def spread (m : Nat) : Nat := (m &&& S.first) * S.planes
/-- `Y` in the lanes where bit 0 of `b` is set, `Z` in the others. -/
def choose (b Y Z : Nat) : Nat := force ((b &&& S.starts) * S.full) fun m => (Y &&& m) ||| (Z ^^^ (Z &&& m))
/-- `len` bits from `lo` on, moved to `off`. -/
def move (X lo len off : Nat) : Nat := ((X >>> lo) &&& ((2 ^ len - 1) * S.words)) <<< off

def orL (X Y : Nat) : Nat :=
  force (X ||| X >>> 64 ||| X >>> 128) fun a => force (Y ||| Y >>> 64 ||| Y >>> 128) fun b =>
    X ||| Y ||| (((X >>> 128 &&& b) ||| (Y >>> 128 &&& a)) &&& S.first) <<< 64

def xorL (X Y : Nat) : Nat :=
  force (X &&& Y) fun a => ((X ||| Y) ^^^ (a &&& S.first)) ||| (a >>> 128 &&& S.first) <<< 64

def andL (X Y : Nat) : Nat :=
  force (X >>> 64 ||| X >>> 128) fun a => force (Y >>> 64 ||| Y >>> 128) fun b =>
    (X &&& S.spread (Y ^^^ (Y &&& b))) ||| (Y &&& S.spread (X ^^^ (X &&& a))) ||| (a &&& b &&& S.first) <<< 64

/-- In plane 0: the bits that are not constants, and the least and the greatest value. -/
def loose (X : Nat) : Nat := (X >>> 64 ||| X >>> 128) &&& S.first
def low (X : Nat) : Nat := (X ^^^ (X &&& S.loose X)) &&& S.first
def high (X : Nat) : Nat := (X ||| S.loose X) &&& S.first

/-- A sum or difference, from its value at both ends. -/
def ends (X Y a b : Nat) : Nat := (a &&& S.first) ||| ((S.loose X ||| S.loose Y ||| (a ^^^ b)) &&& S.first) <<< 64
def addL (X Y : Nat) : Nat := force (S.low X + S.low Y) fun a => S.ends X Y a (S.high X + S.high Y)
def subL (X Y : Nat) : Nat :=
  force (S.low X + S.starts <<< 64 - S.high Y) fun a => S.ends X Y a (S.high X + S.starts <<< 64 - S.low Y)
def nonzero (X : Nat) : Nat := ((X + S.first) >>> 64) &&& S.starts

def shrL (A : Nat) : Nat → Nat → Nat
  | 0, X => X
  | t + 1, X => force (shrL A t X) fun Y => force ((A >>> t) &&& S.starts) fun b =>
      bif Nat.beq b 0 then Y else S.choose b (S.move Y (2 ^ t) (64 - 2 ^ t) 0) Y

end Shape

/-! ## One lane -/

/-- An operation on constants. -/
def opLane (o : Op) (a b c : Nat) : Nat :=
  bif Nat.blt (a ||| b ||| c) top then (o.eval (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)).toNat
  else ones <<< 64

def Shape.byLanes (S : Shape) (o : Op) (X Y Z : Nat) : Nat :=
  pack S.w (fun c => opLane o (S.lane X c) (S.lane Y c) (S.lane Z c)) S.n

/-- Bit `i` is bit `t` of `64 m + i`. -/
def labelWord (m : Nat) : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | t + 6 => bif m.testBit t then ones else 0

def inPlane (m v kn : Nat) : Nat → Nat
  | 0 => v &&& kn
  | 1 => 0
  | 2 => ones ^^^ kn
  | t + 3 => labelWord m t &&& (ones ^^^ kn)

/-- Input `m`, whose bits in `kn` are those of `v`. -/
def inLane (K m v kn : Nat) : Nat :=
  bif Nat.ble (64 * (m + 1)) (2 ^ K) then pack 64 (inPlane m v kn) (K + 3) else (v &&& kn) ||| (ones ^^^ kn) <<< 64

/-- Entry `i` of `fixBits`. -/
def fixOne (i : Nat) : List Bits → Nat → Arg → Arg
  | [], _, l => l
  | s :: r, v, l => fixOne i r (v / 2 ^ s.len) (bif Nat.beq s.i i then
      fit l s.lo ++ ⟨.c (BitVec.ofNat 64 v), 0, s.len⟩ :: Sym.skip (fit l 64) (s.lo + s.len) else l)

def argLane (K m : Nat) (l : Arg) : Nat := inLane K m (minV l).toNat (~~~(minV l ^^^ maxV l)).toNat

/-! ## Functions -/

def tableOf : List Stmt → Nat → Trie Stmt → Trie Stmt
  | [], _, t => t
  | s :: r, i, t => tableOf r (i + s.width) (t.set i s)

/-- A function with its statements and results in tables. -/
structure Prep where
  nIn : Nat
  stmts : Trie Stmt
  outs : Trie Atom

def prep (f : Fn) : Option Prep :=
  bif wfBody f.nIn f.body then some ⟨f.nIn, tableOf f.body f.nIn .nil, Trie.ofList f.outs⟩ else none

def Prep.out (P : Prep) (j : Nat) : Atom := (P.outs.get j).getD (.c 0)

/-- The nodes that have been evaluated, with the bits for which. -/
abbrev Memo := Trie (Nat × Nat)
abbrev Ev := Atom → Nat → Memo → Nat × Memo

def catL (S : Shape) (ev : Ev) (need : Nat) : List Slice → Nat → Memo → Nat × Memo
  | [], _, M => (0, M)
  | s :: r, off, M =>
    bif Nat.ble 64 off then (0, M) else
    force (min s.len (min (64 - s.lo) (64 - off))) fun len =>
    force ((need >>> off) % 2 ^ len) fun nd =>
    bif Nat.beq nd 0 then catL S ev need r (off + s.len) M else
    match ev s.src (nd <<< s.lo) M with
    | (X, M) =>
      match catL S ev need r (off + s.len) M with
      | (Y, M) => force (S.move X s.lo len off ||| Y) fun R => (R, M)

/-- `y` where bit 0 of `b` is set, else `z`. -/
def pickL (S : Shape) (b : Nat) (y z : Memo → Nat × Memo) (M : Memo) : Nat × Memo :=
  force (b &&& S.starts) fun b =>
  bif Nat.beq b 0 then z M else bif Nat.beq b S.starts then y M else
  match y M with
  | (Y, M) => match z M with
    | (Z, M) => force (S.choose b Y Z) fun R => (R, M)

def evens {α : Type} : List α → List α
  | a :: _ :: r => a :: evens r
  | l => l

def selL (S : Shape) (ev : Ev) (need : Nat) : Nat → Nat → List Atom → Memo → Nat × Memo
  | 0, _, l => ev (l.headD (.c 0)) need
  | k + 1, A, l => pickL S A (selL S ev need k (A >>> 1) (evens l.tail)) (selL S ev need k (A >>> 1) (evens l))

def both (ev : Ev) (f : Nat → Nat → Nat) (x y : Atom) (need : Nat) (M : Memo) : Nat × Memo :=
  match ev x need M with
  | (X, M) => match ev y need M with
    | (Y, M) => force (f X Y) fun R => (R, M)

def muxL (S : Shape) (ev : Ev) (x y z : Atom) (need : Nat) (M : Memo) : Nat × Memo :=
  match ev x ones M with
  | (C, M) =>
    bif Nat.beq (C &&& S.starts) C then pickL S C (ev y need) (ev z need) M else (S.unknown, M)

def shiftL (S : Shape) (ev : Ev) (x y : Atom) (M : Memo) : Nat × Memo :=
  match ev y ones M with
  | (A, M) =>
    bif Nat.beq (A &&& 63 * S.starts) A then
      match ev x ones M with
      | (X, M) => force (S.shrL A 6 X) fun R => (R, M)
    else (S.unknown, M)

def otherL (S : Shape) (ev : Ev) (o : Op) (x y z : Atom) (M : Memo) : Nat × Memo :=
  match ev x ones M with
  | (X, M) => match ev y ones M with
    | (Y, M) => match ev z ones M with
      | (Z, M) => force (S.byLanes o X Y Z) fun R => (R, M)

def choiceL (S : Shape) (ev : Ev) (x : Atom) (alts : List Atom) (need : Nat) (M : Memo) : Nat × Memo :=
  match ev x ones M with
  | (A, M) =>
    force ((alts.length - 1).log2 + 1) fun k =>
    bif Nat.ble k 64 && Nat.beq (A &&& (2 ^ k - 1) * S.starts) A then selL S ev need k A alts M else (S.unknown, M)

def keep (i need : Nat) (r : Nat × Memo) : Nat × Memo :=
  match r with
  | (X, M) => (X, M.set i (need, X))

def opL (S : Shape) (ev : Ev) (i need : Nat) (M : Memo) (o : Op) (x y z : Atom) : Nat × Memo :=
  match o with
  | .mux => muxL S ev x y z need M
  | .shr => shiftL S ev x y M
  | .or => keep i need (both ev S.orL x y need M)
  | .xor => keep i need (both ev S.xorL x y need M)
  | .and => keep i need (both ev S.andL x y need M)
  | .add => keep i ones (both ev S.addL x y ones M)
  | .sub => keep i ones (both ev S.subL x y ones M)
  | o => keep i ones (otherL S ev o x y z M)

def stmtL (S : Shape) (ev : Ev) (i need : Nat) (M : Memo) : Stmt → Nat × Memo
  | .op o x y z => opL S ev i need M o x y z
  | .cat l => keep i need (catL S ev need l 0 M)
  | .sel x alts => choiceL S ev x alts need M
  | _ => (S.unknown, M)

def inputL (S : Shape) (bits : List Bits) (vals : Trie Nat) (i : Nat) : Nat :=
  bif bits.any (fun s => Nat.beq s.i i) then
    pack S.w (fun c => argLane S.K i (fixOne i bits ((vals.get c).getD 0) (whole (.n i)))) S.n
  else S.const (inLane S.K i 0 0)

def nodeL (S : Shape) (P : Prep) (bits : List Bits) (vals : Trie Nat) (ev : Ev) (i need : Nat) (M : Memo) : Nat × Memo :=
  bif Nat.blt i P.nIn then force (inputL S bits vals i) fun X => keep i ones (X, M) else
  match P.stmts.get i with
  | some s => stmtL S ev i need M s
  | none => (S.unknown, M)

def stepL (S : Shape) (P : Prep) (bits : List Bits) (vals : Trie Nat) (ev : Ev) : Ev
  | .c v, _, M => force (S.const v.toNat) fun X => (X, M)
  | .n i, need, M =>
    match M.get i with
    | some (nd, X) => bif Nat.beq (need &&& nd) need then (X, M) else nodeL S P bits vals ev i (need ||| nd) M
    | none => nodeL S P bits vals ev i need M

def evL (S : Shape) (P : Prep) (bits : List Bits) (vals : Trie Nat) : Nat → Ev
  | 0 => fun _ _ M => (S.unknown, M)
  | d + 1 => fun a need M => stepL S P bits vals (evL S P bits vals d) a need M

def allL (ev : Ev) : List Atom → Memo → List Nat × Memo
  | [], M => ([], M)
  | a :: r, M =>
    match ev a ones M with
    | (X, M) => match allL ev r M with
      | (l, M) => (X :: l, M)

def depth : Nat := 100000

/-- The words of lane `c`, if they are constants. -/
def constsAt (S : Shape) (c : Nat) : List Nat → Option (List W)
  | [] => some []
  | X :: r => force (S.lane X c) fun L => bif Nat.blt L top then (constsAt S c r).map (BitVec.ofNat 64 L :: ·) else none

/-- For each value `v` of the bits, the results numbered in `outs` are constants that pass `P v`. -/
def constLanes (F : Prep) (bits : List Bits) (outs : List Nat) (P : Nat → List W → Bool) : Bool :=
  let n := 2 ^ bitsLen bits
  let S := Shape.of 0 n
  let l := (allL (evL S F bits (Trie.ofList (List.range n)) depth) (outs.map F.out) .nil).1
  bits.all (fun s => Nat.ble s.len 64) && allBelow (fun c => (constsAt S c l).any (P c)) n

/-! ## What lies above a table lookup, case by case -/

def labelOf (L : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => labelOf L t + ((L >>> (64 * (9 + t))) % 2) <<< t

/-- The value of a lane, if it is a constant or one of the `k` inputs. -/
def decode (K k L : Nat) : SV :=
  bif Nat.blt L top then .c (BitVec.ofNat 64 L) else
  force (labelOf L (K - 6)) fun m =>
  bif Nat.blt m k && Nat.ble (64 * (m + 1)) (2 ^ K) && Nat.beq L (inLane K m 0 0) then .n m else .poison

abbrev Top := SEnv × Bld
abbrev TEv := Atom → Top → SV × Top

def topAll (ev : TEv) : List Atom → Top → List SV × Top
  | [], s => ([], s)
  | a :: r, s =>
    match ev a s with
    | (x, s) => match topAll ev r s with
      | (l, s) => (x :: l, s)

def topCat (ev : TEv) : List Slice → Top → Option (List Slice) × Top
  | [], s => (some [], s)
  | p :: r, s =>
    match ev p.src s with
    | (x, e, b) =>
      match x.slices b with
      | none => (none, e, b)
      | some (l, b) =>
        match topCat ev r (e, b) with
        | (t, s) => (t.map (fit (Sym.skip (fit l 64) p.lo) p.len ++ ·), s)

def topOp (kb : Bool) (ev : TEv) (o : Op) (x : SV) (y z : Atom) (s : Top) : SV × Top :=
  match ev y s with
  | (y, s) => match ev z s with
    | (z, e, b) => match mkOpK kb o x y z b with
      | (r, b) => (r, e, b)

def topOpAt (kb : Bool) (ev : TEv) (o : Op) (x : SV) (y z : Atom) (s : Top) : SV × Top :=
  match x with
  | .c v => bif o == .mux then (bif v == 0 then ev z s else ev y s) else topOp kb ev o (.c v) y z s
  | x => topOp kb ev o x y z s

def topStmt (kb : Bool) (ev : TEv) (s : Top) : Stmt → SV × Top
  | .op o x y z =>
    match ev x s with
    | (x, s) => topOpAt kb ev o x y z s
  | .cat l =>
    match topCat ev l s with
    | (some t, s) => (ofSlices (fit t 64), s)
    | (none, s) => (.poison, s)
  | .sel x alts =>
    match ev x s with
    | (.c v, s) => ev (alts.getD v.toNat (.c 0)) s
    | (x, s) => match topAll ev alts s with
      | (l, e, b) => match mkSel x l b with
        | (r, b) => (r, e, b)
  | _ => (.poison, s)

def topStep (kb : Bool) (P : Prep) (known : Nat → SV) (ev : TEv) : TEv
  | .c v, s => (.c v, s)
  | .n i, s =>
    match s.1.get i with
    | some v => (v, s)
    | none =>
      match known i with
      | .poison =>
        match P.stmts.get i with
        | some st => match topStmt kb ev s st with
          | (v, e, b) => (v, e.set i v, b)
        | none => (.poison, s)
      | v => (v, s)

def topEv (kb : Bool) (P : Prep) (known : Nat → SV) : Nat → TEv
  | 0 => fun _ s => (.poison, s)
  | d + 1 => fun a s => topStep kb P known (topEv kb P known d) a s

def knownIn (k : Nat) (bits : List Bits) (v : Nat) (other : Nat → SV) (i : Nat) : SV :=
  bif Nat.blt i k then (let l := fixOne i bits v (whole (.n i)); bif Arg.lt k l then ofSlices l else .poison) else other i

def knownAt (S : Shape) (k : Nat) (M : Memo) (c i : Nat) : SV :=
  match M.get i with
  | some (nd, X) => bif Nat.beq nd ones then force (S.lane X c) (decode S.K k) else .poison
  | none => .poison

/-- The results agree in case `v`. -/
def sameTop (kb : Bool) (F G : Prep) (bits : List Bits) (known : Nat → SV) (a b : List Atom) (v : Nat) : Bool :=
  match topAll (topEv kb F (knownIn F.nIn bits v known) depth) a (.nil, Bld.init F.nIn) with
  | (x, _, B) =>
    match topAll (topEv kb G (knownIn F.nIn bits v fun _ => .poison) depth) b (.nil, B) with
    | (y, _, B) =>
      match toAtoms x B with
      | none => false
      | some (x, B) =>
        match toAtoms y B with
        | none => false
        | some (y, B) => finish B && x == y

/-- The results numbered in `outs` agree, for every value of `bits`; inputs are followed by labels of `K` bits. -/
def sameLanes (kb : Bool) (K : Nat) (F G : Prep) (bits : List Bits) (outs : List Nat) : Bool :=
  let n := 2 ^ bitsLen bits
  let S := Shape.of K n
  let M := (allL (evL S F bits (Trie.ofList (List.range n)) depth) (outs.map F.out) .nil).2
  Nat.beq F.nIn G.nIn && bits.all (fun s => Nat.ble s.len 64 && Nat.blt s.i F.nIn) &&
    allBelow (fun c => sameTop kb F G bits (knownAt S F.nIn M c) (outs.map F.out) (outs.map G.out) c) n

/-- Every result belongs to a group of results that agree by cases (as `sameByCases`, at a fraction of the cost). -/
def sameByLanes (kb : Bool) (f g : Fn) (groups : List (List Bits × List Nat)) : Bool :=
  Nat.beq f.outs.length g.outs.length && allBelow (fun j => groups.any (·.2.contains j)) f.outs.length &&
    match prep f, prep g with
    | some F, some G => groups.all fun p => sameLanes kb ((64 * f.nIn).log2 + 1) F G p.1 p.2
    | _, _ => false

end NistP.Word.Lanes
