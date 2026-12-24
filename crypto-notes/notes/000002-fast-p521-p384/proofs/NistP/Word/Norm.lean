import Isa.Sym.Value
/-!
# Normalising word functions

A function is run on symbolic values with the simplifying constructors of the symbolic executor.  This one
procedure specialises a function at constant or partly constant arguments, inlines calls, drops dead code,
and, run on two functions with one builder, compares them.  The proofs are in `NormSound.lean`.
-/
namespace NistP.Word
open Isa Isa.Sym

abbrev SEnv := Trie SV

def SEnv.atom (e : SEnv) : Atom → SV
  | .c v => .c v
  | .n i => (e.get i).getD .poison

def SEnv.setAll (e : SEnv) : Nat → Nat → List SV → SEnv
  | _, 0, _ => e
  | _, _, [] => e
  | i, k + 1, v :: r => SEnv.setAll (e.set i v) (i + 1) k r

def symCat (e : SEnv) : List Slice → Bld → Option (List Slice × Bld)
  | [], b => some ([], b)
  | s :: r, b =>
    match (e.atom s.src).slices b with
    | none => none
    | some (l, b) =>
      match symCat e r b with
      | none => none
      | some (t, b) => some (fit (Sym.skip (fit l 64) s.lo) s.len ++ t, b)

def pureSlices : SV → Option (List Slice)
  | .c v => some (whole (.c v))
  | .n i => some (whole (.n i))
  | .cat l => some l
  | _ => none

def minV (l : List Slice) : W := catEval (fun _ => 0) l
def maxV (l : List Slice) : W := catEval (fun _ => -1) l

/-- The bits of a sum or difference that the constant bits of the operands fix: mask and value. -/
def knownBits (o : Op) (x y : List Slice) : W × W :=
  let both := ~~~(minV x ^^^ maxV x) &&& ~~~(minV y ^^^ maxV y)
  match o with
  | .add => (both &&& ~~~((minV x + minV y) ^^^ (maxV x + maxV y)), minV x + minV y)
  | .sub => (both &&& ~~~((minV x - maxV y) ^^^ (maxV x - minV y)), minV x - maxV y)
  | .sar => bif minV y == maxV y then
      ((~~~(minV x ^^^ maxV x)).sshiftRight (min (minV y).toNat 63), (minV x).sshiftRight (min (minV y).toNat 63)) else (0, 0)
  | _ => (0, 0)

/-- `mkOp`; with `kb`, bits of sums that are fixed by constant bits become constants. -/
def mkOpA (kb : Bool) (o : Op) (x y z : SV) (b : Bld) : SV × Bld :=
  let r := mkOp [] o x y z b
  bif kb && (o == .add || o == .sub || o == .sar) then
    match pureSlices x, pureSlices y with
    | some u, some v =>
      let k := knownBits o u v
      bif Nat.beq k.1.toNat 0 then r else mkOp [] (.tern 202) (.c k.1) (.c k.2) r.1 r.2
    | _, _ => r
  else r

def bitImm : Op → Option Nat
  | .and => some 0xc0
  | .or => some 0xfc
  | .xor => some 0x3c
  | .tern i => some i
  | _ => none

/-- The bits of a bitwise operation that differ for some values of the unknown bits. -/
def unknownBits (o : Op) (x y z : List Slice) : W :=
  let r := o.eval (minV x) (minV y) (minV z)
  (r ^^^ o.eval (minV x) (minV y) (maxV z)) ||| (r ^^^ o.eval (minV x) (maxV y) (minV z)) |||
  (r ^^^ o.eval (minV x) (maxV y) (maxV z)) ||| (r ^^^ o.eval (maxV x) (minV y) (minV z)) |||
  (r ^^^ o.eval (maxV x) (minV y) (maxV z)) ||| (r ^^^ o.eval (maxV x) (maxV y) (minV z)) |||
  (r ^^^ o.eval (maxV x) (maxV y) (maxV z))

def mkBit (o : Op) (x y z : List Slice) (b : Bld) : SV × Bld :=
  let r := mkOp [] o (ofSlices x) (ofSlices y) (ofSlices z) b
  mkOp [] (.tern 202) (.c (unknownBits o x y z)) r.1 (.c (o.eval (minV x) (minV y) (minV z))) r.2

/-- A bitwise operation, byte by byte from bit `p` on. -/
def mkBytes (o : Op) (x y z : List Slice) : Nat → Nat → Bld → Option (List Slice × Bld)
  | 0, _, b => some ([], b)
  | k + 1, p, b =>
    let r := mkBit o (extS x p 8) (extS y p 8) (extS z p 8) b
    match r.1.slices r.2 with
    | none => none
    | some (l, b) =>
      match mkBytes o x y z k (p + 8) b with
      | none => none
      | some (t, b) => some (fit l 8 ++ t, b)

def isConst : SV → Bool
  | .c _ => true
  | _ => false

/-- With `kb`, what is known of parts of words is kept apart from what is not. -/
def mkOpK (kb : Bool) (o : Op) (x y z : SV) (b : Bld) : SV × Bld :=
  match (bif kb then bitImm o else none) with
  | some imm =>
    match pureSlices x, pureSlices y, pureSlices z with
    | some u, some v, some w =>
      bif isConst x && isConst y && isConst z then mkOp [] o x y z b else
      match ternSlices true imm u v w with
      | some l => (ofSlices l, b)
      | none =>
        match mkBytes o u v w 8 0 b with
        | some (l, b) => (ofSlices l, b)
        | none => (.poison, b)
    | _, _, _ => mkOp [] o x y z b
  | none => mkOpA kb o x y z b

/-- How calls are treated: function, arguments, number of results. -/
abbrev Call := Nat → List SV → Nat → Bld → List SV × Bld

def nodesFrom (i : Nat) : Nat → List SV
  | 0 => []
  | k + 1 => .n i :: nodesFrom (i + 1) k

def keepCall : Call := fun f args k b =>
  match toAtoms args b with
  | none => ([], b)
  | some (l, b) => let r := b.node (.app f l k); (nodesFrom r.1 k, r.2)

def symStmt (kb : Bool) (call : Call) (s : Stmt) (i : Nat) (e : SEnv) (b : Bld) : SEnv × Bld :=
  match s with
  | .op o x y z => let r := mkOpK kb o (e.atom x) (e.atom y) (e.atom z) b; (e.set i r.1, r.2)
  | .cat l =>
      match symCat e l b with
      | none => (e, b)
      | some (t, b) => (e.set i (ofSlices (fit t 64)), b)
  | .sel x alts => let r := mkSel (e.atom x) (alts.map e.atom) b; (e.set i r.1, r.2)
  | .app f args k => let r := call f (args.map e.atom) k b; (e.setAll i k r.1, r.2)
  | .assert _ => (e, b)

/-- The statements marked in `dead` are left out. -/
def symBody (kb : Bool) (call : Call) : List Stmt → List Bool → Nat → SEnv → Bld → SEnv × Bld
  | [], _, _, e, b => (e, b)
  | s :: r, true :: d, i, e, b => symBody kb call r d (i + s.width) e b
  | s :: r, d, i, e, b => let t := symStmt kb call s i e b; symBody kb call r d.tail (i + s.width) t.1 t.2

def symFn (kb : Bool) (call : Call) (g : Fn) (dead : List Bool) (args : List SV) (b : Bld) : List SV × Bld :=
  bif wfBody g.nIn g.body then
    let t := symBody kb call g.body dead g.nIn (SEnv.setAll .nil 0 g.nIn args) b
    (g.outs.map t.1.atom, t.2)
  else ([], b)

/-- Calls of functions in `t` are inlined, to the depth given; the others stay. -/
def callAt (t : Trie Fn) : Nat → Call
  | 0 => keepCall
  | d + 1 => fun f args k b =>
    match t.get f with
    | some g => symFn false (callAt t d) g [] args b
    | none => keepCall f args k b

/-! ## Dead code (a choice only; nothing needs to be proved of it) -/

def markAtoms (live : Trie Unit) : List Atom → Trie Unit
  | [] => live
  | .c _ :: r => markAtoms live r
  | .n i :: r => markAtoms (live.set i ()) r

def anyLive (live : Trie Unit) (i : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => (live.get i).isSome || anyLive live (i + 1) k

def numbered : List Stmt → Nat → List (Nat × Stmt) → List (Nat × Stmt)
  | [], _, acc => acc
  | s :: r, i, acc => numbered r (i + s.width) ((i, s) :: acc)

def deadAux : List (Nat × Stmt) → Trie Unit → List Bool → List Bool
  | [], _, acc => acc
  | (i, s) :: r, live, acc =>
    bif anyLive live i s.width then deadAux r (markAtoms live s.atoms) (false :: acc)
    else deadAux r live (true :: acc)

def deadOf (g : Fn) : List Bool := deadAux (numbered g.body g.nIn []) (markAtoms .nil g.outs) []

/-! ## The tools -/

def noAssertBody (l : List Stmt) : Bool :=
  l.all fun s => match s with
    | .assert _ => false
    | _ => true

def finish (b : Bld) : Bool := wfBody b.base b.body && noAssertBody b.body

/-- An argument made of pieces of the inputs and of constants. -/
abbrev Arg := List Slice

def Arg.val (x : List W) (a : Arg) : W := catEval (x.getD · 0) a

def Arg.lt (k : Nat) (a : Arg) : Bool := (a.map (·.src)).all (·.lt k)

/-- The arguments `0 .. k-1` as they are. -/
def idArgs (k : Nat) : List Arg := (List.range k).map fun i => whole (.n i)

/-- `g` at the arguments `args`, as a function of `k` inputs. -/
def normAt (kb : Bool) (t : Trie Fn) (d : Nat) (g : Fn) (k : Nat) (args : List Arg) : Option Fn :=
  let r := symFn kb (callAt t d) g (deadOf g) (args.map ofSlices) (Bld.init k)
  match toAtoms r.1 r.2 with
  | none => none
  | some (outs, b) =>
    bif finish b && args.all (·.lt k) && Nat.beq outs.length g.outs.length then some ⟨k, b.body, outs⟩ else none

/-- `g` with the calls of `t` inlined, simplified, without dead code. -/
def flatten (t : Trie Fn) (d : Nat) (g : Fn) : Option Fn :=
  match normAt false t d g g.nIn (idArgs g.nIn) with
  | none => none
  | some h => normAt false .nil 0 h h.nIn (idArgs h.nIn)

/-- `g` with bitwise operations taken apart into bytes, without dead code. -/
def flattenBytes (g : Fn) : Option Fn :=
  match normAt true .nil 0 g g.nIn (idArgs g.nIn) with
  | none => none
  | some h => normAt false .nil 0 h h.nIn (idArgs h.nIn)

/-- Two functions have the same normal form at the arguments `args`, made of `k` inputs. -/
def sameAt (kb : Bool) (t : Trie Fn) (d : Nat) (f g : Fn) (df dg : List Bool) (k : Nat) (args : List Arg) : Bool :=
  let r := symFn kb (callAt t d) f df (args.map ofSlices) (Bld.init k)
  let s := symFn kb (callAt t d) g dg (args.map ofSlices) r.2
  match toAtoms r.1 s.2 with
  | none => false
  | some (x, b) =>
    match toAtoms s.1 b with
    | none => false
    | some (y, b) =>
      finish b && args.all (·.lt k) && Nat.beq x.length f.outs.length && Nat.beq y.length g.outs.length && x == y

def sameFn (t : Trie Fn) (d : Nat) (f g : Fn) : Bool :=
  Nat.beq f.nIn g.nIn && sameAt false t d f g (deadOf f) (deadOf g) f.nIn (idArgs f.nIn)

/-- The function with the results numbered in `l` only. -/
def _root_.Isa.Fn.pick (f : Fn) (l : List Nat) : Fn := ⟨f.nIn, f.body, l.map (f.outs.getD · (.c 0))⟩

/-- `len` bits of input `i` from bit `lo` on. -/
structure Bits where
  i : Nat
  lo : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

def Bits.slice (s : Bits) : Slice := ⟨.n s.i, s.lo, s.len⟩

/-- The arguments with the named bits replaced by those of `v`. -/
def fixBits : List Bits → Nat → List Arg → List Arg
  | [], _, a => a
  | s :: r, v, a =>
    fixBits r (v / 2 ^ s.len) (a.modify s.i fun l =>
      fit l s.lo ++ ⟨.c (BitVec.ofNat 64 v), 0, s.len⟩ :: Sym.skip (fit l 64) (s.lo + s.len))

def bitsLen : List Bits → Nat
  | [] => 0
  | s :: r => s.len + bitsLen r

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

/-- The results numbered in `outs` agree, for every value of `bits`. -/
def sameCases (f g : Fn) (bits : List Bits) (outs : List Nat) : Bool :=
  match flatten .nil 0 (f.pick outs), flatten .nil 0 (g.pick outs) with
  | some f', some g' =>
    Nat.beq f'.nIn g'.nIn && bits.all (fun s => Nat.ble s.len 64) &&
      allBelow (fun v => sameAt true .nil 0 f' g' [] [] f'.nIn (fixBits bits v (idArgs f'.nIn))) (2 ^ bitsLen bits)
  | _, _ => false

/-- Every result belongs to a group of results that agree by cases. -/
def sameByCases (f g : Fn) (groups : List (List Bits × List Nat)) : Bool :=
  Nat.beq f.outs.length g.outs.length && allBelow (fun j => groups.any (·.2.contains j)) f.outs.length &&
    match flattenBytes f, flattenBytes g with
    | some f', some g' => groups.all fun p => sameCases f' g' p.1 p.2
    | _, _ => false

/-- The functions of a table (numbered from `i`) whose numbers satisfy `p`. -/
def pickTable (p : Nat → Bool) : List (Option Fn) → Nat → Trie Fn
  | [], _ => .nil
  | none :: r, i => pickTable p r (i + 1)
  | some f :: r, i => bif p i then (pickTable p r (i + 1)).set i f else pickTable p r (i + 1)

end NistP.Word
