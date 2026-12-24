import NistP.Edge.Core
import NistP.Word.Norm
import NistP.Word.ProcC
import NistP.Edge.Sym.Cells
/-!
# A symbolic executor from the small language to word functions

Nothing here is trusted: `Sound.lean` proves that what the executor accepts holds of `run`.
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

inductive Ref where
  | obj (j st : Nat)
  | glob (g : Nat)
  deriving DecidableEq, Inhabited, Repr

inductive V where
  | k (n : Nat)
  | w (a : Num)
  | ix (a x : Num) (k c : Nat)          -- a = k x + c
  | d (lo hi : Num)
  | test (a : SV) (neg : Bool)          -- 1 if a is not 0, or, with neg, if it is
  | less (x : Num) (k c : Nat)          -- c - k x
  | cap (x : Num) (n : Nat)             -- the lesser of x and n
  | lin (a : Num) (e : ProcC.At)        -- a = e, modulo 2^64
  | far (a : Nat)                       -- the start of array a, of which windows are objects
  | least (n : Nat)                     -- an integer from n on
  | ptr (r : Ref) (lo hi off : Nat) (ex : Bool)        -- ex: the upper bound is exact
  | row (r : Ref) (lo hi : Nat) (x : Num) (k c : Nat) (ex mov : Bool)   -- at k x + c; mov: the bounds move along
  | fn (f : String)
  | void
  | unset                               -- nothing is known
  deriving DecidableEq, Inhabited, Repr

structure Obj where
  stamp : Nat
  ew : Nat
  len : Nat
  out : Bool
  cells : Cells
  deriving Inhabited

structure S where
  b : Bld
  fault : SV
  nz : List SV
  vars : Trie V
  nvars : Nat
  objs : Trie Obj
  top : Nat
  fresh : Nat
  tests : List SV       -- the words on which the path was chosen, the last first

inductive Param where
  | word
  | arr (obj : Nat) (reads writes : Bool)
  | num (n : Nat)       -- this integer
  deriving DecidableEq, Inhabited, Repr

/-- The objects of a call: width of the elements, bytes, whether it is written. -/
structure Shape where
  ew : Nat
  len : Nat
  out : Bool
  deriving DecidableEq, Inhabited, Repr

/-- A function computes word function number `id`, if number `fault` gives 0. -/
structure Sum where
  name : String
  params : List Param
  objs : List Shape
  over : Bool          -- objects that are written may overlap those that are not
  ret : Bool
  id : Nat
  fault : Option Nat
  deriving DecidableEq, Inhabited, Repr

inductive Src where
  | arg (i : Nat) | cell (i : Nat) | ret | lo | hi
  deriving DecidableEq, Inhabited, Repr

/-- After a call, results of the form `raw` are replaced by `nice`. -/
structure Rule where
  name : String
  ins : List Src
  bounds : List Nat
  outs : List Src
  most : List Nat
  raw : Fn
  nice : Fn
  deriving Inhabited, Repr

structure Turn where
  slot : Nat
  id : Nat
  fn : Fn
  fault : Option (Nat × Fn)
  deriving Inhabited

structure Env where
  funcs : List (String × Func)
  globs : Trie Obj
  sums : List Sum
  rules : List Rule
  turns : List Turn
  caps : List Nat
  sets : List Nat       -- the variables that are assigned, with repetitions: for choices only
  nArg : Nat
  over : Bool
  wins : List (Nat × ProcC.At) := []    -- object j is a window of this array, from this element on
  tabs : List (Nat × Nat) := []         -- constant data that is such an array
  raw : Trie (Nat × Array Cell) := .nil  -- constant data as it lies
  path : List Bool := []                -- whether the words that the first branches test are other than 0

/-- Steps that only add to the builder. -/
abbrev BM := StateT Bld Option
abbrev SM := StateT S Option

def fail {σ α : Type} : StateT σ Option α := fun _ => none
def check {σ : Type} (c : Bool) : StateT σ Option Unit := fun s => bif c then some ((), s) else none
def some? {σ α : Type} (o : Option α) : StateT σ Option α := fun s => o.map (·, s)
def peek {σ α : Type} (f : σ → α) : StateT σ Option α := fun s => some (f s, s)
def lift {α : Type} (x : S → BM α) : SM α := fun s => (x s s.b).map fun r => (r.1, { s with b := r.2 })

def isPoison : SV → Bool
  | .poison => true
  | _ => false

def build (f : Bld → SV × Bld) : BM SV := fun b =>
  let r := f b
  bif isPoison r.1 then none else some r

def cst (n : Nat) : SV := .c (BitVec.ofNat 64 n)
def op (o : Isa.Op) (x y : SV) (z : SV := .c 0) : BM SV := build (mkOp [] o x y z)

def same (x y : SV) : BM Bool := fun b => do let (a, b) ← toAtom x b; let (c, b) ← toAtom y b; pure (a == c, b)
def sameAll : List SV → List SV → BM Bool
  | [], [] => pure true
  | x :: l, y :: r => do let a ← same x y; let b ← sameAll l r; pure (a && b)
  | _, _ => pure false

def builds (f : Bld → List SV × Bld) (n : Nat) : BM (List SV) := fun b =>
  let r := f b
  bif Nat.beq r.1.length n && !r.1.any isPoison then some r else none
def app (id : Nat) (args : List SV) (n : Nat) : BM (List SV) := builds (keepCall id args n) n
def inline (g : Fn) (args : List SV) : BM (List SV) := builds (symFn false keepCall g [] args) g.outs.length

def isNil : SV → Bool
  | .c v => Nat.beq v.toNat 0
  | _ => false

def addFault (a : SV) : SM Unit := bif isNil a then pure () else do
  let f ← lift fun s => op .or s.fault a
  fun s => some ((), { s with fault := f })

/-! ## Integers -/

def ofNum (a : Num) : V :=
  match a.v with
  | .c v => .k v.toNat
  | _ => .w a

def mk (v : SV) (most : Nat) (weak : Nat := top) : V := ofNum ⟨v, min most top, bif Nat.blt weak 4294967296 then weak else top⟩

def num : V → BM Num
  | .k n => bif Nat.ble n top then pure ⟨cst n, n, n⟩ else fail
  | .w a | .ix a .. | .lin a _ => pure a
  | .test a false => do pure ⟨← op .mux a (cst 1) (cst 0), 1, top⟩
  | .test a true => do pure ⟨← op .eqz a (cst 0), 1, top⟩
  | .cap a n => do check (Nat.ble n top); pure ⟨← op .mux (← op .ltu (cst n) a.v) (cst n) a.v, min a.most n, top⟩
  | _ => fail

def wide : V → BM (SV × SV)
  | .d a b => pure (a.v, b.v)
  | .k n => bif Nat.blt n (2 ^ 128) then pure (cst n, cst (n / 2 ^ 64)) else fail
  | v => do pure ((← num v).v, cst 0)

def pair (lo hi : Num) : V :=
  match lo.v, hi.v with
  | .c a, .c b => .k (a.toNat + 2 ^ 64 * b.toNat)
  | _, b => bif b == .c 0 then .w lo else .d lo hi

def mkD (lo hi : SV) : V := pair ⟨lo, top, top⟩ ⟨hi, top, top⟩

/-- The numbers up to `m` stand for themselves in type `t`. -/
def plain (t : Ty) (m : Nat) : Bool := bif t.signed then Nat.blt (2 * m) (2 ^ t.bits) else Nat.blt m (2 ^ t.bits)
def ones (m : Nat) : Nat := 2 ^ m.log2 * 2 - 1
def funnel (lo hi : SV) (n : Nat) : BM SV := do op .or (← op .shr lo (cst n)) (← op .shl hi (cst (64 - n)))

def shift128 (left signed : Bool) (lo hi : SV) (n : Nat) : BM V :=
  bif Nat.beq n 0 then pure (mkD lo hi) else
  bif left then
    bif Nat.blt n 64 then do pure (mkD (← op .shl lo (cst n)) (← funnel lo hi (64 - n)))
    else do pure (mkD (cst 0) (← op .shl lo (cst (n - 64))))
  else bif signed then
    bif Nat.blt n 64 then do pure (mkD (← funnel lo hi n) (← op .sar hi (cst n)))
    else do pure (mkD (← op .sar hi (cst (n - 64))) (← op .sar hi (cst 63)))
  else
    bif Nat.blt n 64 then do pure (mkD (← funnel lo hi n) (← op .shr hi (cst n)))
    else do pure (mkD (← op .shr hi (cst (n - 64))) (cst 0))

def isZero (v : SV) : Bool := v == .c 0

def bin128' (o : Edge.Op) (t : Ty) (x y : V) : BM V := do
  let (a, b) ← wide x
  match o with
  | .shl | .shr =>
    match y with
    | .k n => do check (Nat.blt n 128 && (o == .shr || t.wraps)); shift128 (o == .shl) t.signed a b n
    | _ => fail
  | _ => do
    let (c, d) ← wide y
    match o with
    | .and => do pure (mkD (← op .and a c) (← op .and b d))
    | .or => do pure (mkD (← op .or a c) (← op .or b d))
    | .xor => do pure (mkD (← op .xor a c) (← op .xor b d))
    | .add => do check t.wraps; pure (mkD (← op .add a c) (← op .adc b d (← op (.carry 64) a c)))
    | .sub => do check t.wraps; pure (mkD (← op .sub a c) (← op .sbb b d (← op (.borrow 64) a c)))
    | .mul => do
      check t.wraps
      bif isZero b && isZero d then do pure (mkD (← op .mul a c) (← op .umulh a c))
      else do
        check (← same b (← op .sar a (cst 63)))
        check (← same d (← op .sar c (cst 63)))
        pure (mkD (← op .mul a c) (← op .smulh a c))
    | _ => fail

def upTo : V → Nat
  | .k n => n
  | .w a | .ix a .. | .lin a _ => a.most
  | .test .. => 1
  | .d lo hi => lo.most + 2 ^ 64 * hi.most
  | _ => 2 ^ 128

def within128 (m : Nat) : V → V
  | .w a => .w { a with most := min a.most m }
  | .d lo hi => .d lo { hi with most := min hi.most (m / 2 ^ 64) }
  | v => v

def bound128 (o : Edge.Op) (t : Ty) (x y : V) : Option Nat :=
  bif Nat.blt (upTo x) (2 ^ 128) && Nat.blt (upTo y) (2 ^ 128) && !t.signed then
    match o, y with
    | .or, _ => some (ones (max (upTo x) (upTo y)))
    | .shr, .k n => some (upTo x >>> n)
    | .shl, .k n => some (upTo x <<< n)
    | _, _ => none
  else none

def bounded128 (o : Edge.Op) (t : Ty) (x y : V) : BM V := do
  let r ← bin128' o t x y
  pure (match bound128 o t x y with | some m => within128 m r | none => r)

/-- Sums and products that may not overflow. -/
def exact128 (o : Edge.Op) (t : Ty) (x y : V) : BM V :=
  bif t.signed then do
    check (o == .mul)
    let (a, b) ← wide x
    let (c, d) ← wide y
    check (← same b (← op .sar a (cst 63)))
    check (← same d (← op .sar c (cst 63)))
    pure (mkD (← op .mul a c) (← op .smulh a c))
  else do
    let m := bif o == .add then upTo x + upTo y else upTo x * upTo y
    check (Nat.blt m (2 ^ 128))
    pure (within128 m (← bin128' o { t with wraps := true } x y))

def bin128 (o : Edge.Op) (t : Ty) (x y : V) : BM V :=
  bif !t.wraps && (o == .add || o == .mul) then exact128 o t x y else
  match x, y with
  | .d _ hi, .k n => bif o == .shr && !t.signed && Nat.beq n 64 then pure (ofNum hi) else bounded128 o t x y
  | _, _ => bounded128 o t x y

/-- The affine form of a sum or product with a constant. -/
def affine (o : Edge.Op) (x : V) (n : Nat) (r : V) : V :=
  match r with
  | .w r =>
    let (a, k, c) := match x with
      | .ix _ a k c => (a, k, c)
      | .w a => (a, 1, 0)
      | _ => (r, 1, 0)
    match x, o with
    | .ix .., .add | .w _, .add => bif Nat.ble (k * a.most + c + n) top then .ix r a k (c + n) else .w r
    | .ix .., .mul | .w _, .mul => bif Nat.ble (n * k * a.most + n * c) top then .ix r a (n * k) (n * c) else .w r
    | _, _ => .w r
  | r => r

def bin64 (nz : List SV) (o : Edge.Op) (t : Ty) (a b : Num) : BM V :=
  let full := Nat.beq t.bits 64 && t.wraps
  match o with
  | .and => do pure (mk (← op .and a.v b.v) (min a.most b.most) (min a.weak b.weak))
  | .or => do pure (mk (← op .or a.v b.v) (ones (max a.most b.most)) (ones (max a.weak b.weak)))
  | .xor => do pure (mk (← op .xor a.v b.v) (ones (max a.most b.most)))
  | .add => do check (full || plain t (a.most + b.most)); pure (mk (← op .add a.v b.v) (a.most + b.most) (a.weak + b.weak))
  | .mul => do
    check (full || plain t (a.most * b.most) && plain t a.most && plain t b.most)
    pure (mk (← op .mul a.v b.v) (a.most * b.most) (a.weak * b.weak))
  | .sub => do check full; pure (mk (← op .sub a.v b.v) top)
  | .shl => do check (full && Nat.blt b.most 64); pure (mk (← op .shl a.v b.v) top)
  | .shr => do
    check (Nat.blt b.most t.bits)
    bif plain t a.most && !(Nat.beq t.bits 64 && t.signed) then
      match b.v with
      | .c n => do pure (mk (← op .shr a.v b.v) (a.most >>> n.toNat) (a.weak >>> n.toNat))
      | _ => do pure (mk (← op .shr a.v b.v) a.most)
    else do check (Nat.beq t.bits 64 && t.signed); pure (mk (← op .sar a.v b.v) top)
  | .lt => do
    check (plain t a.most && plain t b.most)
    match b.v with
    | .c n => bif Nat.blt a.most n.toNat then pure (.k 1) else do pure (mk (← op .ltu a.v b.v) 1)
    | _ => do pure (mk (← op .ltu a.v b.v) 1)
  | .gt => do check (plain t a.most && plain t b.most); pure (mk (← op .ltu b.v a.v) 1)
  | .ne => do check (isZero b.v); pure (.test a.v false)
  | .eq => do check (isZero b.v); pure (.test a.v true)
  | .ctz => do check (Nat.beq t.bits 64 && nz.contains a.v); pure (mk (← op .tzcnt a.v (cst 0)) 63)
  | .clz => do check (Nat.beq t.bits 64 && nz.contains a.v); pure (mk (← op .lzcnt a.v (cst 0)) 63)
  | _ => fail

/-- The difference of two values that lie a known distance apart; a bit that is compared with 0; the tests of slices at an index. -/
def short (o : Edge.Op) (t : Ty) : V → V → Option V
  | .ix a x k c, .ix _ y k' c' =>
    bif o == .sub && x.v == y.v && Nat.beq k k' && Nat.ble c' c && plain t a.most then some (.k (c - c')) else
    bif o == .lt && x.v == y.v && Nat.beq k k' && Nat.ble c' c && !t.signed then some (.k 0) else none
  | .k n, .ix a .. => bif o == .lt && Nat.ble a.most n && !t.signed then some (.k 0) else
    bif o == .sub && Nat.ble a.most n && !t.wraps && plain t n then some (.least (n - a.most)) else none
  | .ix _ _ k c, .k m => bif o == .and && Nat.beq m (2 ^ m.succ.log2 - 1) && Nat.beq (k % 2 ^ m.succ.log2) 0 then some (.k (c % 2 ^ m.succ.log2)) else
    bif (o == .eq || o == .ne) && Nat.blt m c then some (.k (o == .ne).toNat) else none
  | .ix a x k c, .w y => bif o == .sub && x.v == y.v && Nat.beq k 1 && plain t a.most then some (.k c) else none
  | .w a, .k 0 => bif o == .ne && Nat.ble a.most 1 then some (.w a) else none
  | _, _ => none

def scale (k : Int) (e : ProcC.At) : ProcC.At := ⟨k * e.c, e.t.map fun x => (k * x.1, x.2)⟩

def linOf : V → Option ProcC.At
  | .k n => some ⟨n, []⟩
  | .lin _ e => some e
  | _ => none

def linear (o : Edge.Op) (t : Ty) (x y r : V) : V :=
  match r, linOf x, linOf y with
  | .w a, some e, some f =>
    bif Nat.beq t.bits 64 && !(e.t.isEmpty && f.t.isEmpty) then
      match o, e.t, f.t with
      | .add, _, _ => .lin a ⟨e.c + f.c, e.t ++ f.t⟩
      | .sub, _, _ => .lin a ⟨e.c - f.c, e.t ++ (scale (-1) f).t⟩
      | .mul, [], _ => .lin a (scale e.c f)
      | .mul, _, [] => .lin a (scale f.c e)
      | _, _, _ => r
    else r
  | _, _, _ => r

def bin (nz : List SV) (o : Edge.Op) (t : Ty) (x y : V) : BM V :=
  match x, y with
  | .k a, .k b => do pure (.k (← some? (o.eval t a b)))
  | .test a neg, .k 0 => bif o == .ne then pure (.test a neg) else bif o == .eq then pure (.test a !neg) else fail
  | x, .cap a n => do
    let i ← num x
    check (o == .lt && !t.signed)
    bif Nat.blt i.most n then do pure (mk (← op .ltu i.v a.v) 1) else do check (x == .k n); pure (.k 0)
  | .least m, .k n => bif o == .lt && !t.signed && Nat.ble n m then pure (.k 0) else fail
  | .less x k c, .less y k' c' =>
    bif o == .sub && x.v == y.v && Nat.beq k k' && Nat.ble c' c && plain t c then pure (.k (c - c')) else fail
  | _, _ =>
    match short o t x y with
    | some r => pure r
    | none =>
    bif Nat.beq t.bits 128 then bin128 o t x y else do
      check (Nat.ble t.bits 64)
      let r ← bin64 nz o t (← num x) (← num y)
      match x, y with
      | x, .k n => pure (linear o t x (.k n) (affine o x n r))
      | .k n, y => pure (linear o t (.k n) y (affine o y n r))
      | x, y => pure (linear o t x y r)

def cast (s t : Ty) : V → BM V
  | .k n => pure (.k (t.pat (s.val n)))
  | .test a neg => do check (plain s 1 && Nat.ble 1 t.bits); pure (.test a neg)
  | .d lo hi => do
    check (Nat.beq s.bits 128)
    bif Nat.beq t.bits 128 then pure (.d lo hi) else do
      check (Nat.ble t.bits 64)
      bif Nat.beq t.bits 64 then pure (ofNum lo) else do pure (mk (← op (.ext 0 t.bits) lo.v (cst 0)) (2 ^ t.bits - 1))
  | x => do
    let a ← num x
    bif plain s a.most && Nat.blt a.most (2 ^ t.bits) then pure x
    else bif Nat.ble t.bits s.bits && Nat.ble t.bits 64 then
      bif Nat.blt a.most (2 ^ t.bits) then pure x else do pure (mk (← op (.ext 0 t.bits) a.v (cst 0)) (2 ^ t.bits - 1))
    else do
      check (Nat.beq s.bits 64 && s.signed && Nat.beq t.bits 128)
      pure (mkD a.v (← op .sar a.v (cst 63)))

/-! ## Objects -/

def objOf (E : Env) (s : S) : Ref → Option Obj
  | .glob g => E.globs.get g
  | .obj j st => (s.objs.get j).filter fun o => Nat.blt j s.top && Nat.beq o.stamp st

/-- The element at byte `off`, of `n` bytes. -/
def fits (o : Obj) (lo hi off n : Nat) : Bool :=
  Nat.beq n o.ew && Nat.beq (off % n) 0 && Nat.ble lo off && Nat.ble (off + n) hi && Nat.ble hi o.len

def cellsBy (o : Obj) : Nat → Nat → Nat → Option (List Num)
  | _, _, 0 => some []
  | i, k, n + 1 => do let a ← o.cells.get i; let r ← cellsBy o (i + k) k n; pure (a :: r)

def cellsAt (o : Obj) (i k n : Nat) : Option (List Num) := bif Nat.beq k 1 then o.cells.list i (i + n) [] else cellsBy { o with cells := o.cells.part i (i + k * n + 1) } i k n

def forget (objs : Trie Obj) : Nat → Trie Obj
  | 0 => objs
  | j + 1 =>
    match objs.get j with
    | some o => bif o.out then forget objs j else forget (objs.set j { o with cells := .nil }) j
    | none => forget objs j

def setBy (t : Cells) : Nat → Nat → List Num → Cells
  | _, _, [] => t
  | i, k, a :: r => setBy (t.set i a) (i + k) k r

def setCells (t : Cells) (i k : Nat) (l : List Num) : Cells := bif Nat.beq k 1 then t.setList i l else setBy t i k l

/-- Object `j` has been written. -/
def wrote (E : Env) (j : Nat) (o : Obj) (cells : Cells) : SM Unit := fun s =>
  let objs := s.objs.set j { o with cells }
  some ((), { s with objs := bif E.over && Nat.blt j E.nArg then forget objs E.nArg else objs })

/-- `n` bytes of whole elements from `off` on. -/
def spans (o : Obj) (lo hi off n : Nat) : Bool :=
  Nat.beq (off % o.ew) 0 && Nat.beq (n % o.ew) 0 && Nat.ble lo off && Nat.ble (off + n) hi && Nat.ble hi o.len

def rowCount (o : Obj) (hi k c n : Nat) (mov : Bool) : Nat := (bif mov then o.len - hi else hi - c - n) / k + 1

def rows (o : Obj) (lo hi : Nat) (x : Num) (k c n : Nat) (mov : Bool) : Option Nat :=
  let m := min (rowCount o hi k c n mov) (x.weak + 1)
  bif spans o lo hi c n && Nat.beq (k % o.ew) 0 && Nat.blt 0 k && Nat.blt x.most m && Nat.ble m top then some m else none

/-- The index is below `count`, if the second result is 0. -/
def below (x : Num) (count : Nat) : BM (Num × SV) := do
  check (Nat.blt 0 count && Nat.ble count top)
  pure (⟨x.v, min x.most (count - 1), min x.weak (count - 1)⟩, ← op .ltu (cst (count - 1)) x.v)

/-- Before an access to `n` bytes. -/
def settle (E : Env) (s : S) (n : V) : V → BM (V × SV)
  | .row r lo hi x k c ex mov => do
    let .k n := n | fail
    let o ← some? (objOf E s r)
    let count := rowCount o hi k c n mov
    bif Nat.ble count x.weak || Nat.ble count x.most then do
      let y ← below x count
      pure (.row r lo hi y.1 k c ex mov, y.2)
    else pure (.row r lo hi x k c ex mov, cst 0)
  | p => pure (p, cst 0)

def faulty (x : S → BM (V × SV)) : SM V := do let r ← lift x; addFault r.2; pure r.1

def seen (ew : Nat) (a : Num) : BM V :=
  bif Nat.blt ew 8 then do pure (mk (← op (.ext 0 (8 * ew)) a.v (cst 0)) (min a.most (256 ^ ew - 1))) else pure (ofNum a)

def load (E : Env) (s : S) (n : Nat) : V → BM V
  | .ptr r lo hi off _ => do
    let o ← some? (objOf E s r)
    check (fits o lo hi off n)
    seen n (← some? (o.cells.get (off / n)))
  | .row r lo hi x k c _ mov => do
    let o ← some? (objOf E s r)
    let m ← some? (rows o lo hi x k c n mov)
    check (Nat.beq n o.ew)
    let l ← some? (cellsAt o (c / n) (k / n) m)
    seen n ⟨← build (mkSel x.v (l.map (·.v))), top, top⟩
  | _ => fail

/-- A part of an element. -/
def partLoad (E : Env) (s : S) (n : Nat) : V → Option (BM V)
  | .ptr r lo hi off _ => do
    let o ← objOf E s r
    guard (Nat.blt 0 n && Nat.blt n o.ew && Nat.ble o.ew 8 && Nat.beq (o.ew % n) 0 && Nat.beq (off % n) 0 && Nat.ble lo off && Nat.ble (off + n) hi && Nat.ble hi o.len)
    let a ← o.cells.get (off / o.ew)
    pure do let w ← op (.ext (8 * (off % o.ew)) (8 * n)) a.v (cst 0); pure (mk w (256 ^ n - 1))
  | _ => none

/-- From constant data with parts of several kinds. -/
def rawLoad (E : Env) (n : Nat) : V → Option V
  | .ptr (.glob g) lo hi off _ => do
    let d ← E.raw.get g
    let o ← E.globs.get g
    guard (Nat.ble lo off && Nat.ble (off + n) hi && Nat.ble hi o.len && Nat.beq (d.1 % n) 0 && Nat.beq (off % n) 0)
    match ← decode ((List.range n).map fun i => d.2.getD (off + i) .unset) with
    | .int x => pure (.k x)
    | .fn f => pure (.fn f)
    | .ptr p => do let _ ← E.globs.get p.blk; pure (.ptr (.glob p.blk) p.lo p.hi p.off true)
    | .unset => none
  | _ => none

def muxRows (x : SV) (a : Num) : Nat → List Num → BM (List Num)
  | _, [] => pure []
  | j, c :: r => do
    let v ← op .mux (← op .xor x (cst j)) c.v a.v
    pure (⟨v, max c.most a.most, top⟩ :: (← muxRows x a (j + 1) r))

/-- A write: the object and its new elements. -/
abbrev Write := Nat × Obj × Cells
def commit (E : Env) (x : S → BM Write) : SM Unit := do let r ← lift x; wrote E r.1 r.2.1 r.2.2

def store (E : Env) (n : Nat) (p v : V) (s : S) : BM Write := do
  let a ← num v
  check (Nat.blt a.most (256 ^ n))
  match p with
  | .ptr (.obj j st) lo hi off _ => do
    let o ← some? (objOf E s (.obj j st))
    check (fits o lo hi off n && o.out)
    pure (j, o, o.cells.set (off / n) a)
  | .row (.obj j st) lo hi x k c _ mov => do
    let o ← some? (objOf E s (.obj j st))
    let m ← some? (rows o lo hi x k c n mov)
    check (o.out && Nat.beq n o.ew)
    let l ← muxRows x.v a 0 (← some? (cellsAt o (c / n) (k / n) m))
    pure (j, o, setCells o.cells (c / n) (k / n) l)
  | _ => fail

def fill (E : Env) (p v n : V) (s : S) : BM Write :=
  match p, v, n with
  | .ptr (.obj j st) lo hi off _, .k 0, .k n => do
    let o ← some? (objOf E s (.obj j st))
    check (spans o lo hi off n && o.out)
    pure (j, o, o.cells.lay (off / o.ew) (off / o.ew + n / o.ew) (.same ⟨cst 0, 0, 0⟩))
  | _, _, _ => fail

/-- The blocks differ. -/
def sepBlocks (E : Env) (a b : Ref) (out : Bool) : Bool :=
  match a, b with
  | .glob g, .glob h => !Nat.beq g h
  | .obj i _, .obj j _ => !Nat.beq i j && (Nat.ble E.nArg i || Nat.ble E.nArg j)
  | .obj i _, .glob _ | .glob _, .obj i _ => Nat.ble E.nArg i || out

/-- Ranges inside two objects, of which those marked are written, share no byte. -/
def sepRanges (E : Env) (a : Ref) (oa : Bool) (x n : Nat) (b : Ref) (ob : Bool) (y k : Nat) : Bool :=
  sepBlocks E a b (oa || ob) ||
  match a, b with
  | .obj i _, .obj j _ =>
    bif Nat.beq i j then Nat.ble (x + n) y || Nat.ble (y + k) x else (oa && ob) || (!E.over && (oa || ob))
  | .glob _, .glob _ => Nat.ble (x + n) y || Nat.ble (y + k) x
  | _, _ => false

def apart (E : Env) (s : S) (p n q k : V) : Bool :=
  match p, q with
  | .ptr a _ _ x _, .ptr b _ _ y _ =>
    match objOf E s a, objOf E s b with
    | some oa, some ob =>
      match n, k with
      | .k n, .k k => sepBlocks E a b (oa.out || ob.out) ||
          Nat.ble (x + n) oa.len && Nat.ble (y + k) ob.len && sepRanges E a oa.out x n b ob.out y k
      | .least _, .least _ | .least _, .k _ | .k _, .least _ => sepBlocks E a b (oa.out || ob.out)
      | _, _ => false
    | _, _ => false
  | _, _ => false

def selRows (o : Obj) (x : SV) (k m : Nat) : Nat → Nat → BM (List Num)
  | _, 0 => pure []
  | i, n + 1 => do
    let l ← some? (cellsAt o i k m)
    let v ← build (mkSel x (l.map (·.v)))
    pure (⟨v, 256 ^ o.ew - 1, top⟩ :: (← selRows o x k m (i + 1) n))

def copy (E : Env) (over : Bool) (d p n : V) (s : S) : BM Write :=
  match d, p, n with
  | .ptr (.obj j st) lo hi off _, .row r lo' hi' x k c _ mov, .k n => do
    let o ← some? (objOf E s (.obj j st))
    let o' ← some? (objOf E s r)
    let m ← some? (rows o' lo' hi' x k c n mov)
    check (spans o lo hi off n && o.out && Nat.beq o.ew o'.ew && (over || sepRanges E (.obj j st) true 0 o.len r o'.out 0 o'.len))
    pure (j, o, setCells o.cells (off / o.ew) 1 (← selRows o' x.v (k / o.ew) m (c / o.ew) (n / o.ew)))
  | .ptr (.obj j st) lo hi off _, .ptr r lo' hi' off' _, .k n => do
    let o ← some? (objOf E s (.obj j st))
    let o' ← some? (objOf E s r)
    check (spans o lo hi off n && spans o' lo' hi' off' n && o.out && Nat.beq o.ew o'.ew &&
      (over || sepRanges E (.obj j st) true off n r o'.out off' n))
    check (o'.cells.full (off' / o.ew) (off' / o.ew + n / o.ew))
    pure (j, o, o.cells.paste (off / o.ew) o'.cells (off' / o.ew) (n / o.ew))
  | _, _, _ => fail

/-- The new pointer, and a word that is 0 if it may be formed. -/
def step (size : Int) (t : Ty) (p i : V) : BM (V × SV) :=
  match p, i with
  | .ptr r lo hi off ex, .k n =>
    let o := off + size * t.val n
    bif decide (lo ≤ o ∧ o ≤ hi) then pure (.ptr r lo hi o.toNat ex, cst 0) else fail
  | .row r lo hi x k c ex mov, .k n =>
    let o := c + size * t.val n
    bif decide (lo ≤ o ∧ o + (bif mov then 0 else k * x.most : Nat) ≤ hi) then pure (.row r lo hi x k o.toNat ex mov, cst 0) else fail
  | .ptr r lo hi off ex, i => do
    let a ← num i
    let e := size.toNat
    let (x, k, c) := match i with
      | .ix _ x k c => (x, e * k, off + e * c)
      | _ => (a, e, off)
    check (decide (0 < size) && Nat.blt 0 k && Nat.ble lo c)
    bif Nat.ble (c + k * x.most) hi then do check (plain t a.most); pure (.row r lo hi x k c ex false, cst 0)
    else do
      check (Nat.ble (c + e) hi && Nat.beq t.bits 64 && Nat.blt hi (2 ^ 63))
      let y ← below x ((hi - c - e) / k + 1)
      pure (.row r lo hi y.1 k c ex false, y.2)
  | _, _ => fail

/-- Element `e` of array `a`, in the window that has it. -/
def resolve (E : Env) (s : S) (a : Nat) (e : ProcC.At) (size : Option Nat) : Option V :=
  E.wins.zipIdx.findSome? fun x => (objOf E s (.obj x.2 0)).bind fun o =>
    let d := (e.c - x.1.2.c).toNat * o.ew
    bif Nat.beq x.1.1 a && x.1.2.t == e.t && decide (x.1.2.c ≤ e.c) && Nat.blt d o.len && size.all (Nat.beq o.ew) && Nat.blt x.2 E.nArg then
      some (.ptr (.obj x.2 0) 0 o.len d false) else none

def farOf (E : Env) (s : S) : Code → Code → Option Nat
  | .get x, _ => match s.vars.get x with | some (.far a) => some a | _ => none
  | .glob _, .num _ => none
  | .glob g, _ => E.tabs.lookup g
  | _, _ => none

def farStep (E : Env) (s : S) (a : Nat) (size : Int) (t : Ty) : V → Option V
  | .k n => bif decide (0 < size) then resolve E s a ⟨t.val n, []⟩ size.toNat else none
  | .lin _ e => bif decide (0 < size) && Nat.beq t.bits 64 && !t.signed then resolve E s a e size.toNat else none
  | _ => none

def near (E : Env) (s : S) : V → Option V
  | .far a => resolve E s a ⟨0, []⟩ none
  | v => some v

def birth (n align : Nat) : SM V := fun s =>
  bif Nat.blt 0 align && Nat.beq (align % min align 8) 0 then
    some (.ptr (.obj s.top s.fresh) 0 n 0 true,
      { s with objs := s.objs.set s.top ⟨s.fresh, min align 8, n, true, .nil⟩, top := s.top + 1, fresh := s.fresh + 1 })
  else none

def alive (E : Env) (s : S) : V → Bool
  | .ptr r .. | .row r .. => (objOf E s r).isSome
  | .unset | .void => false
  | _ => true

def narrow : V → V → Option V
  | .ptr r lo hi off _, .k n => bif Nat.ble lo off && Nat.ble (off + n) hi then some (.ptr r off (off + n) off true) else none
  | .row r lo hi x k c _ mov, .k n =>
    bif Nat.ble lo c && Nat.ble (c + n + bif mov then 0 else k * x.most) hi then some (.row r c (c + n) x k c true true) else none
  | _, _ => none

def span : V → Option V
  | .ptr _ _ hi off ex => some (bif ex then .k (hi - off) else .least (hi - off))
  | .row _ _ hi x k c true mov => bif mov then some (.k (hi - c)) else bif Nat.ble (c + k * x.most) hi then some (.less x k (hi - c)) else none
  | _ => none

def need (c : S → Bool) : SM Unit := fun s => check (c s) s

def setVar (x : Nat) (v : V) : SM Unit := fun s =>
  bif Nat.blt x s.nvars then some ((), { s with vars := s.vars.set x v }) else none

/-! ## Branches -/

def mergeNum (c : SV) (a b : Num) : BM Num :=
  bif a.v == b.v then pure ⟨a.v, max a.most b.most, max a.weak b.weak⟩
  else do pure ⟨← op .mux c a.v b.v, max a.most b.most, top⟩

def isInt : V → Bool
  | .k n => Nat.ble n top
  | .w _ | .ix .. | .test .. | .cap .. | .lin .. => true
  | _ => false

def isWide : V → Bool
  | .d .. | .w _ | .ix .. | .test .. => true
  | .k n => Nat.blt n (2 ^ 128)
  | _ => false

def mergeV (c : SV) (x y : V) : BM V :=
  bif x == y then pure x
  else bif isInt x && isInt y then do pure (ofNum (← mergeNum c (← num x) (← num y)))
  else bif isWide x && isWide y then do
    let (a, b) ← wide x
    let (a', b') ← wide y
    pure (mkD (← op .mux c a a') (← op .mux c b b'))
  else pure .unset

/-- The values of the two arms of an expression. -/
def mergeE (c : SV) (x y : V) : BM V :=
  match x, y with
  | .k n, .w a => do bif (← same c (← op .ltu (cst n) a.v)) && Nat.ble n top then pure (.cap { a with most := top } n) else mergeV c x y
  | _, _ => mergeV c x y

/-- The entries below `n` that both have. -/
def mergeT {α : Type} (f : α → α → BM α) (x y : Trie α) : Nat → BM (Trie α)
  | 0 => pure .nil
  | n + 1 =>
    match x.get n, y.get n with
    | some a, some b => do let r ← f a b; pure ((← mergeT f x y n).set n r)
    | _, _ => mergeT f x y n

def mergeEach (c : SV) (x y : Cells) (lo hi : Nat) : Nat → Cells → BM Cells
  | 0, r => pure r
  | n + 1, r =>
    match x.get (lo + n), y.get (lo + n) with
    | some a, some b => do mergeEach c x y lo hi n (r.setAt (lo + n) (← mergeNum c a b) lo hi)
    | _, _ => mergeEach c x y lo hi n r

def mergeLeaf (c : SV) (n : Nat) (x : Cells) : Cells → Nat → Nat → BM Cells
  | .split p a b, lo, hi =>
    bif Nat.ble hi p then mergeLeaf c n x a lo hi else bif Nat.ble p lo then mergeLeaf c n x b lo hi
    else do let r ← mergeLeaf c n x b p hi; pure (.split p (← mergeLeaf c n x a lo p) r)
  | .nil, _, _ => pure .nil
  | y, lo, hi => bif x.equal y then pure x else mergeEach c x y lo hi (min hi n - lo) .nil

/-- The elements lo ≤ k < hi, below `n`, that both have. -/
def mergeCells (c : SV) (n : Nat) : Cells → Cells → Nat → Nat → BM Cells
  | .split p a b, y, lo, hi =>
    bif Nat.ble hi p then mergeCells c n a y lo hi else bif Nat.ble p lo then mergeCells c n b y lo hi
    else do let r ← mergeCells c n b (y.part p hi) p hi; pure (.split p (← mergeCells c n a (y.part lo p) lo p) r)
  | .nil, _, _, _ => pure .nil
  | x, y, lo, hi => mergeLeaf c n x y lo hi

def mergeObj (c : SV) (a b : Obj) : BM Obj := do
  check (Nat.beq a.stamp b.stamp && Nat.beq a.ew b.ew && Nat.beq a.len b.len && a.out == b.out)
  pure { a with cells := .split Cells.far (← mergeCells c (a.len / a.ew) a.cells b.cells 0 Cells.far) .nil }

def allLive (t : Trie Obj) : Nat → Bool
  | 0 => true
  | n + 1 => (t.get n).isSome && allLive t n

def merge (c : SV) (y n : S) : BM (Trie V × Trie Obj × SV) := do
  check (Nat.beq y.top n.top && Nat.beq y.nvars n.nvars && allLive y.objs y.top && allLive n.objs n.top)
  let vars ← mergeT (mergeV c) y.vars n.vars n.nvars
  let objs ← mergeT (mergeObj c) y.objs n.objs n.top
  pure (vars, objs, ← op .mux c y.fault n.fault)

def branch {α : Type} (c : SV) (a b : SM α) (join : α → α → BM α) : SM α := fun s => do
  let (x, y) ← a { s with nz := c :: s.nz }
  let (z, n) ← b { s with b := y.b, fresh := y.fresh }
  let (r, b1) ← join x z n.b
  let (m, b2) ← merge c y n b1
  pure (r, { n with b := b2, vars := m.1, objs := m.2.1, fault := m.2.2, nz := s.nz })

/-- The way that the path takes, which is a fault if the word says otherwise. -/
def assume (v : SV) (nz : Bool) : SM Unit := do
  addFault (← lift fun _ => bif nz then op .eqz v (cst 0) else pure v)
  fun s => some ((), { s with tests := v :: s.tests })

/-- What a condition says: decided, or a word that is 0 or not. -/
def cond : V → Option (Bool ⊕ SV × Bool)
  | .k n => some (.inl (n != 0))
  | .test a neg => some (.inr (a, neg))
  | .w a | .ix a .. | .lin a _ => some (.inr (a.v, false))
  | _ => none

/-- A pointer to an object that lives, and a function, are true. -/
def condAt (E : Env) (v : V) : SM (Bool ⊕ SV × Bool) := fun s =>
  (match v with
    | .ptr r .. => (objOf E s r).map fun _ => .inl true
    | .fn _ => some (.inl true)
    | v => cond v : Option (Bool ⊕ SV × Bool)).map (·, s)

/-! ## Calls by summary -/

def width (o : Shape) : Nat := o.len / o.ew

def fitArgs (E : Env) (s : S) (objs : List Shape) : List Param → List V → BM (List SV)
  | [], [] => pure []
  | .word :: ps, v :: vs => do let a ← num v; pure (a.v :: (← fitArgs E s objs ps vs))
  | .num n :: ps, .k n' :: vs => do check (Nat.beq n n'); fitArgs E s objs ps vs
  | .arr i reads writes :: ps, .ptr r lo hi off _ :: vs => do
    let h ← some? objs[i]?
    let o ← some? (objOf E s r)
    check (spans o lo hi off h.len && Nat.beq o.ew h.ew && (!h.out || o.out) && (!writes || h.out))
    let l ← some? (bif reads then cellsAt o (off / o.ew) 1 (width h) else some [])
    pure (l.map (·.v) ++ (← fitArgs E s objs ps vs))
  | _, _ => fail

def pairOk (E : Env) (s : S) (u : Sum) (p : Param) (v : V) (q : Param) (x : V) : Bool :=
  match p, q with
  | .arr i _ _, .arr j _ _ =>
    match v, x with
    | .ptr a _ _ o _, .ptr b _ _ o' _ =>
      match u.objs[i]?, u.objs[j]?, objOf E s a, objOf E s b with
      | some h, some h', some oa, some ob =>
        bif Nat.beq i j then a == b && Nat.beq o o'
        else (!h.out && !h'.out) || (u.over && !(h.out && h'.out)) ||
          Nat.ble (o + h.len) oa.len && Nat.ble (o' + h'.len) ob.len && sepRanges E a oa.out o h.len b ob.out o' h'.len
      | _, _, _, _ => false
    | _, _ => false
  | _, _ => true

def pairsOk (E : Env) (s : S) (u : Sum) : List (Param × V) → Bool
  | x :: r => r.all (fun y => pairOk E s u x.1 x.2 y.1 y.2) && pairsOk E s u r
  | [] => true

def nOut (objs : List Shape) : List Param → Nat
  | .arr i _ true :: ps => width (objs.getD i default) + nOut objs ps
  | _ :: ps => nOut objs ps
  | [] => 0

def backs (E : Env) (objs : List Shape) : List Param → List V → List SV → SM Unit
  | .arr i _ true :: ps, .ptr (.obj j st) lo hi off _ :: vs, y => do
    let h := objs.getD i default
    let o ← some? (← peek (objOf E · (.obj j st)))
    check (spans o lo hi off h.len && Nat.beq o.ew h.ew && o.out)
    wrote E j o (setCells o.cells (off / o.ew) 1 ((y.take (width h)).map (⟨·, 256 ^ o.ew - 1, top⟩)))
    backs E objs ps vs (y.drop (width h))
  | .arr _ _ true :: _, _, _ => fail
  | _ :: ps, _ :: vs, y => backs E objs ps vs y
  | _, _, _ => pure ()

def callFault (g : Option Nat) (ins : List SV) : SM Unit :=
  match g with
  | some g => do addFault ((← lift fun _ => app g ins 1).headD (cst 0))
  | none => pure ()

def bySum (E : Env) (u : Sum) (args : List V) : SM V := do
  let ins ← lift (fitArgs E · u.objs u.params args)
  need (pairsOk E · u (u.params.zip args))
  callFault u.fault ins
  let n := nOut u.objs u.params
  let y ← lift fun _ => app u.id ins (n + u.ret.toNat)
  backs E u.objs u.params args y
  pure (bif u.ret then mk (y.getD n (cst 0)) top else .void)

def bySums (E : Env) (f : String) (args : List V) : List Sum → SM V
  | [] => fail
  | u :: r => fun s =>
    bif u.name == f then
      match bySum E u args s with
      | some x => some x
      | none => bySums E f args r s
    else bySums E f args r s

/-! ## Rules -/

def srcOf (E : Env) (s : S) (args : List V) (ret : V) : Src → BM Num
  | .arg i => num (args.getD i .unset)
  | .ret => num ret
  | .lo => do pure ⟨(← wide ret).1, top, top⟩
  | .hi => do pure ⟨(← wide ret).2, top, top⟩
  | .cell i =>
    match args.getD i .unset with
    | .ptr r lo hi off _ => do
      let o ← some? (objOf E s r)
      check (fits o lo hi off o.ew)
      some? (o.cells.get (off / o.ew))
    | _ => fail

def srcs (E : Env) (s : S) (args : List V) (ret : V) : List Src → BM (List Num)
  | [] => pure []
  | x :: r => do let a ← srcOf E s args ret x; pure (a :: (← srcs E s args ret r))

def within : List Num → List Nat → Bool
  | a :: l, m :: r => Nat.ble a.most m && within l r
  | [], [] => true
  | _, _ => false

def replace (E : Env) (args : List V) : List Src → List SV → List Nat → SM V
  | [.ret], [v], [m] => pure (mk v m)
  | [.lo, .hi], [v, v'], [m, m'] => pure (pair ⟨v, min m top, top⟩ ⟨v', min m' top, top⟩)
  | [.ret, .cell i], [r, v], [mr, m] =>
    match args.getD i .unset with
    | .ptr (.obj j st) _ _ off _ => do
      let o ← some? (← peek (objOf E · (.obj j st)))
      (fun s => some ((), { s with objs := s.objs.set j { o with cells := o.cells.set (off / o.ew) ⟨v, min m top, top⟩ } }) : SM Unit)
      pure (mk r mr)
    | _ => fail
  | _, _, _ => fail

def niceOf (E : Env) (u : Rule) (args : List V) (ins : List Num) (ret : V) (s : S) : BM (List SV) := do
  check (within ins u.bounds)
  let now ← srcs E s args ret u.outs
  check (← sameAll (now.map (·.v)) (← inline u.raw (ins.map (·.v))))
  inline u.nice (ins.map (·.v))

def applyRule (E : Env) (u : Rule) (args : List V) (ins : List Num) (ret : V) : SM V := do
  replace E args u.outs (← lift (niceOf E u args ins ret)) u.most

/-- The rules of this name, with their inputs as they are before the call. -/
def prepare (E : Env) (f : String) (args : List V) : List Rule → SM (List (Rule × List Num))
  | [] => pure []
  | u :: r => fun s =>
    bif u.name == f then
      match lift (srcs E · args .unset u.ins) s with
      | some (l, s) => (do pure ((u, l) :: (← prepare E f args r)) : SM _) s
      | none => prepare E f args r s
    else prepare E f args r s

def applyRules (E : Env) (args : List V) (ret : V) : List (Rule × List Num) → SM V
  | [] => pure ret
  | u :: r => fun s =>
    match applyRule E u.1 args u.2 ret s with
    | some x => some x
    | none => applyRules E args ret r s

/-! ## The turns of a loop as a function -/

inductive Place where
  | var (x : Nat)
  | cell (j i : Nat)
  | capped (x n : Nat)
  deriving DecidableEq, Inhabited, Repr

def Place.other (i : Nat) : Place → Bool
  | .var x | .capped x _ => x != i
  | _ => true

def getP (s : S) : Place → Option Num
  | .var x =>
    match s.vars.get x with
    | some (.k n) => bif Nat.ble n top then some ⟨cst n, n, n⟩ else none
    | some (.w a) | some (.ix a ..) | some (.lin a _) => some a
    | _ => none
  | .capped x n =>
    match s.vars.get x with
    | some (.cap a n') => bif Nat.beq n n' then some a else none
    | _ => none
  | .cell j i => bif Nat.blt j s.top then (s.objs.get j).bind (·.cells.get i) else none

def setP (s : S) (p : Place) (a : Num) : S :=
  match p with
  | .var x => { s with vars := s.vars.set x (ofNum a) }
  | .capped x n => { s with vars := s.vars.set x (.cap a n) }
  | .cell j i =>
    match s.objs.get j with
    | some o => { s with objs := s.objs.set j { o with cells := o.cells.set i a } }
    | none => s

def setAll (s : S) : List Place → List Num → S
  | p :: ps, a :: l => setAll (setP s p a) ps l
  | _, _ => s

def getAll (s : S) : List Place → Option (List Num)
  | [] => some []
  | p :: ps => do let a ← getP s p; let l ← getAll s ps; pure (a :: l)

def closed : V → Bool
  | .k _ | .ptr .. | .fn _ | .least _ | .void => true
  | _ => false

def keepVars (t : Trie V) (drop : Nat → Bool) : Nat → Trie V
  | 0 => .nil
  | n + 1 =>
    match t.get n with
    | some v => bif closed v && !drop n then (keepVars t drop n).set n v else keepVars t drop n
    | none => keepVars t drop n

def emptied (t : Trie Obj) : Nat → Trie Obj
  | 0 => .nil
  | n + 1 =>
    match t.get n with
    | some o => (emptied t n).set n { o with cells := .nil }
    | none => emptied t n

/-- What holds whatever the nodes are. -/
def bare (s : S) (drop : Nat → Bool) : S :=
  { s with nz := [], vars := keepVars s.vars drop s.nvars, objs := emptied s.objs s.top }

def varsKept (base m : Trie V) : Nat → Bool
  | 0 => true
  | n + 1 => (match base.get n with | some v => m.get n == some v | none => true) && varsKept base m n

def objsKept (base m : Trie Obj) : Nat → Bool
  | 0 => true
  | n + 1 =>
    (match base.get n, m.get n with
      | some a, some b => Nat.beq a.stamp b.stamp && Nat.beq a.ew b.ew && Nat.beq a.len b.len && a.out == b.out
      | _, _ => false) && objsKept base m n

def covers (base m : S) : Bool :=
  Nat.beq base.top m.top && Nat.beq base.nvars m.nvars && varsKept base.vars m.vars base.nvars && objsKept base.objs m.objs base.top

/-- No effect on variables or memory. -/
def pureCode : Code → Bool
  | .num _ | .get _ => true
  | .bin _ _ a b => pureCode a && pureCode b
  | .cast _ _ a => pureCode a
  | .ite c a b => pureCode c && pureCode a && pureCode b
  | _ => false

def mostAt (s : S) : Place → Nat
  | .var _ | .capped .. => top
  | .cell j _ => 256 ^ ((s.objs.get j).map (·.ew)).getD 8 - 1

def nodes (s : S) : List Place → Nat → List Num
  | [], _ => []
  | p :: ps, m => ⟨.n m, mostAt s p, top⟩ :: nodes s ps (m + 1)

/-- The values after a turn: those that changed come from `y`, in order. -/
def after : Nat → List Num → List Num → List SV → List Num
  | m, a :: now, old :: olds, y =>
    bif a.v == .n m then old :: after (m + 1) now olds y
    else ⟨y.headD .poison, a.most, top⟩ :: after (m + 1) now olds y.tail
  | _, _, _, _ => []

def changed : Nat → List Num → List SV
  | _, [] => []
  | m, a :: now => bif a.v == .n m then changed (m + 1) now else a.v :: changed (m + 1) now

/-- What a turn gives: the function, its arguments among the places (the counter is last), and the values at its end. -/
structure Made where
  turn : Turn
  keep : List Nat
  now : List Num

def repeated (u : Made) (n : Nat) : Nat → List Num → SM (List Num)
  | 0, vals => pure vals
  | k + 1, vals => do
    let args := u.keep.map fun m => ((vals.map (·.v)) ++ [cst (n - (k + 1))]).getD m .poison
    callFault (u.turn.fault.map (·.1)) args
    let y ← lift fun _ => app u.turn.id args (changed 0 u.now).length
    repeated u n k (after 0 u.now vals y)

/-! ### Choices -/

def sets : Code → List Nat → List Nat
  | .set x e, l => sets e (x :: l)
  | .bin _ _ a b, l | .step _ _ a b, l | .narrow a b, l | .store _ a b, l | .seq a b, l | .loop a b, l
  | .call a b, l | .arg a b, l => sets a (sets b l)
  | .scope x a _ b, l => sets a (sets b (x :: l))
  | .cast _ _ a, l | .span a, l | .toInt a, l | .toPtr a, l | .load _ a, l | .probe _ a, l | .alloca a, l | .ret a, l => sets a l
  | .copy _ a b c, l | .fill a b c, l | .ite a b c, l => sets a (sets b (sets c l))
  | .apart a b c d, l => sets a (sets b (sets c (sets d l)))
  | _, l => l

def gets : Code → List Nat
  | .get x => [x]
  | .bin _ _ a b => gets a ++ gets b
  | .cast _ _ a => gets a
  | .ite c a b => gets c ++ gets a ++ gets b
  | _ => []

def bound : Code → Option Nat
  | .bin .lt _ _ (.num n) | .bin .lt _ _ (.cast _ _ (.num n)) => some n
  | .ite c _ _ | .cast _ _ c | .bin .ne _ c _ => bound c
  | _ => none

def isMin : Code → Bool
  | .call (.fn f) _ => f.endsWith "min"
  | .cast _ _ a => isMin a
  | _ => false

/-- The variables that get the lesser of two values. -/
def caps : Code → List Nat
  | .set x e => bif isMin e then [x] else caps e
  | .seq a b | .ite _ a b => caps a ++ caps b
  | .scope _ _ _ b | .ret b | .loop b _ => caps b
  | _ => []

def limited (cs : List Nat) : Code → Bool
  | .loop (.seq (.ite c .unset .brk) b) _ =>
    (bound c).isSome && (gets c).eraseDups.length > 1 || (gets c).any cs.contains || limited cs b
  | .seq a b | .ite _ a b => limited cs a || limited cs b
  | .scope _ _ _ b | .ret b | .set _ b => limited cs b
  | _ => false

def counter (next : Code) : Nat := (sets next []).foldl min top

/-- The counters of the loops that become functions, inner ones first. -/
def counters (cs : List Nat) : Code → List Nat
  | c@(.loop a n) => counters cs a ++ bif limited cs c then [counter n] else []
  | .seq a b | .ite _ a b => counters cs a ++ counters cs b
  | .scope _ _ _ b | .ret b | .set _ b => counters cs b
  | _ => []

def candidates (E : Env) (s : S) (inner : List Nat) (i : Nat) : List Place :=
  let words := (List.range s.nvars).filter fun x => x != i && inner.count x < E.sets.count x && (getP s (.var x)).isSome
  let fixed := words.filter fun x => E.sets.count x ≤ 1
  let cells := (List.range s.top).flatMap fun j =>
    match s.objs.get j with
    | some o => if o.ew == 8 || o.len > 1 || j < E.nArg then
        ((List.range (o.len / o.ew)).filter fun e => (o.cells.get e).isSome).map (Place.cell j) else []
    | none => []
  (words.filter (fun x => 1 < E.sets.count x)).map .var ++ cells ++ (List.range s.nvars).flatMap fun x =>
    (if fixed.contains x then [.var x] else []) ++ E.caps.filterMap fun y => match s.vars.get y with
      | some (.cap a n) =>
        if inner.count y < E.sets.count y && (fixed.find? fun z => (getP s (.var z)).any (·.v == a.v)).getD y == x then some (.capped y n) else none
      | _ => none

def limitOf (s : S) (c : Code) (i : Nat) : Option Place :=
  ((gets c).find? (· != i)).map fun x => match s.vars.get x with | some (.cap _ n) => .capped x n | _ => .var x

def countOf (s : S) (c : Code) (i : Nat) : Option Nat :=
  bound c <|> match limitOf s c i with
    | some (.capped _ n) => some n
    | some (.var x) => match s.vars.get x with | some (.k n) => some n | _ => none
    | _ => none

/-- The limit is a variable other than the counter, which is below its cap. -/
def limitOk (s : S) (i m : Nat) : Place → Bool
  | .var x => x != i
  | .capped x n => x != i && (getP s (.var i)).any fun a => a.v == .n m && Nat.blt a.most n
  | _ => false

def markSV (live : Trie Unit) : SV → Trie Unit
  | .n i => live.set i ()
  | .cat l => markAtoms live (l.map (·.src))
  | .lazy _ a b c => markAtoms live ((a ++ b ++ c).map (·.src))
  | _ => live

def used (b : Bld) (outs : List SV) (n : Nat) : List Nat :=
  let live := b.rev.foldl (fun live e => bif anyLive live e.1 e.2.width then markAtoms live e.2.atoms else live) (outs.foldl markSV .nil)
  (List.range n).filter fun m => (live.get m).isSome

def matchTurn (u : Turn) (keep : List Nat) (now : List Num) (fault : SV) : BM Unit := do
  let args := keep.map SV.n
  check (← sameAll (changed 0 now) (← inline u.fn args))
  match u.fault with
  | some g => check (← sameAll [fault] (← inline g.2 args))
  | none => check (isZero fault)
  check (← peek finish)

def findTurn (i : Nat) (keep : List Nat) (now : List Num) (s : S) (l : List Turn) : Option Turn :=
  l.find? fun u => Nat.beq u.slot i && (matchTurn u keep now s.fault s.b).isSome

/-! ## The executor -/

inductive Out where
  | next (live : SV)      -- the loop around is left if this is 0
  | ret (v : V)

def joinOut (c : SV) : Out → Out → BM Out
  | .next a, .next b => do pure (.next (← op .mux c a b))
  | .ret a, .ret b => do pure (.ret (← mergeE c a b))
  | _, _ => fail

def returns : Code → Bool
  | .ret _ => true
  | .seq _ b | .scope _ _ _ b => returns b
  | _ => false

def breaks : Code → Bool
  | .brk => true
  | .seq a b | .ite _ a b => breaks a || breaks b
  | .scope _ _ _ b => breaks b
  | _ => false

def enter (F : Func) (args : List V) : SM (Trie V × Nat × Nat) := fun s =>
  bif Nat.beq args.length F.params && Nat.ble F.params F.vars then
    some ((s.vars, s.nvars, s.top), { s with vars := Trie.ofList args, nvars := F.vars })
  else none

def leave (old : Trie V × Nat × Nat) : SM Unit := fun s =>
  bif Nat.ble old.2.2 s.top then some ((), { s with vars := old.1, nvars := old.2.1, top := old.2.2 }) else none

def pop (t : Nat) : SM Unit := fun s => bif Nat.ble t s.top then some ((), { s with top := t }) else none

/-- The value of a pure condition, in the state as it was. -/
def asked (c : SM V) : SM V := fun s => (c s).map fun r => (r.1, { s with b := r.2.b, fault := r.2.fault })

section
variable (E : Env)

mutual
def expr : Nat → Code → SM V
  | 0, _ => fail
  | n + 1, c =>
    match c with
    | .unset => pure .void
    | .num k => pure (.k k)
    | .fn f => pure (.fn f)
    | .glob g => do let o ← some? (E.globs.get g); pure (.ptr (.glob g) 0 o.len 0 true)
    | .get x => do let v ← some? (← peek fun s => (s.vars.get x).bind (near E s)); need (alive E · v); pure v
    | .set x e => do let v ← expr n e; setVar x v; pure v
    | .bin o t a b => do let x ← expr n a; let y ← expr n b; lift (bin ·.nz o t x y)
    | .cast s t a => do let x ← expr n a; lift fun _ => cast s t x
    | .step size t p i => do
      match ← peek (farOf E · p i) with
      | some a => do let i ← expr n i; some? (← peek (farStep E · a size t i))
      | none => do
        let p ← expr n p; let i ← expr n i; need (alive E · p)
        faulty fun _ => step size t p i
    | .narrow p k => do
      let p ← expr n p
      let k ← expr n k
      need (alive E · p)
      some? (narrow p k)
    | .span p => do
      let p ← expr n p
      need (alive E · p)
      some? (span p)
    | .load k p => do
      let p ← expr n p
      match rawLoad E k p with
      | some v => pure v
      | none => do
        match ← peek (partLoad E · k p) with
        | some x => lift fun _ => x
        | none => do let p ← faulty (settle E · (.k k) p); lift (load E · k p)
    | .store k p v => do
      let p ← expr n p; let v ← expr n v; let p ← faulty (settle E · (.k k) p)
      commit E (store E k p v); pure v
    | .probe k p => do
      match ← expr n p with
      | .ptr r lo hi off _ => do
        let o ← some? (← peek (objOf E · r))
        check ((Nat.beq k 1 || Nat.beq k o.ew && Nat.beq (off % o.ew) 0) && Nat.ble lo off && Nat.ble (off + k) hi && Nat.ble hi o.len); pure .void
      | .row r lo hi x a c _ mov => do
        let o ← some? (← peek (objOf E · r))
        let _ ← some? (rows o lo hi x a c o.ew mov)
        check (Nat.beq k 1); pure .void
      | _ => fail
    | .copy over d s k => do
      let d ← expr n d; let s ← expr n s; let k ← expr n k; let s ← faulty (settle E · k s)
      commit E (copy E over d s k); pure d
    | .fill d v k => do let d ← expr n d; let v ← expr n v; let k ← expr n k; commit E (fill E d v k); pure d
    | .apart p a q b => do
      let p ← expr n p; let a ← expr n a; let q ← expr n q; let b ← expr n b
      need (apart E · p a q b); pure .void
    | .alloca k => do
      match ← expr n k with
      | .k k => birth k 16
      | _ => fail
    | .seq a b => do let _ ← expr n a; expr n b
    | .ite c a b => do
      match ← condAt E (← expr n c) with
      | .inl true => expr n a
      | .inl false => expr n b
      | .inr (v, neg) => do
        match ← peek fun s => E.path[s.tests.length]? with
        | some nz => do assume v nz; bif nz != neg then expr n a else expr n b
        | none => bif neg then branch v (expr n b) (expr n a) (mergeE v) else branch v (expr n a) (expr n b) (mergeE v)
    | .call c args => do
      match ← expr n c with
      | .fn f => do call n f (← exprs n args)
      | _ => fail
    | .scope x k align body => do
      match ← expr n k with
      | .k k => do
        let t ← peek (·.top)
        setVar x (← birth k align)
        let r ← expr n body
        pop t
        pure r
      | _ => fail
    | .loop body next => do
      match ← stmt n (.loop body next) with
      | .next live => do check (live == cst 1); pure .void
      | _ => fail
    | _ => fail
termination_by structural n => n

def exprs : Nat → Code → SM (List V)
  | 0, _ => fail
  | n + 1, c =>
    match c with
    | .nil => pure []
    | .arg a r => do let v ← expr n a; need (alive E · v); let l ← exprs n r; pure (v :: l)
    | _ => fail
termination_by structural n => n

def call : Nat → String → List V → SM V
  | 0, _, _ => fail
  | n + 1, f, args =>
    bif E.sums.any (·.name == f) then bySums E f args E.sums else do
      let F ← some? (E.funcs.lookup f)
      let rules ← prepare E f args E.rules
      let old ← enter F args
      let r ← stmt n F.body
      leave old
      match r with
      | .ret v => applyRules E args v rules
      | .next live => do check (live == cst 1); applyRules E args .void rules
termination_by structural n => n

def stmt : Nat → Code → SM Out
  | 0, _ => fail
  | n + 1, c =>
    match c with
    | .brk => pure (.next (cst 0))
    | .ret e => do pure (.ret (← expr n e))
    | .seq a b =>
      match a with
      | .ite c a .unset => bif returns a then stmt n (.ite c (.seq a b) b) else both n (.ite c a .unset) b
      | .seq x y => bif breaks (.seq x y) then stmt n (.seq x (.seq y b)) else both n (.seq x y) b
      | a => both n a b
    | .ite c a b => do
      match ← condAt E (← expr n c) with
      | .inl true => stmt n a
      | .inl false => stmt n b
      | .inr (v, neg) => do
        match ← peek fun s => E.path[s.tests.length]? with
        | some nz => do assume v nz; bif nz != neg then stmt n a else stmt n b
        | none => bif neg then branch v (stmt n b) (stmt n a) (joinOut v) else branch v (stmt n a) (stmt n b) (joinOut v)
    | .scope x k align body => do
      match ← expr n k with
      | .k k => do
        let t ← peek (·.top)
        setVar x (← birth k align)
        let r ← stmt n body
        pop t
        pure r
      | _ => fail
    | .loop body next =>
      match body, !E.turns.isEmpty && limited E.caps c with
      | .seq (.ite c .unset .brk) b, true => outline n c b next (counter next)
      | _, _ => loop n body next
    | c => do let _ ← expr n c; pure (.next (cst 1))
termination_by structural n => n

def both : Nat → Code → Code → SM Out
  | 0, _, _ => fail
  | n + 1, a, b => do
    match ← stmt n a with
    | .ret v => pure (.ret v)
    | .next live => rest n live b
termination_by structural n => n

/-- `b`, if the loop has not been left. -/
def rest : Nat → SV → Code → SM Out
  | 0, _, _ => fail
  | n + 1, live, b =>
    match live with
    | .c v => bif v == 0 then pure (.next live) else stmt n b
    | _ => branch live (stmt n b) (pure (.next (cst 0))) (joinOut live)
termination_by structural n => n

def loop : Nat → Code → Code → SM Out
  | 0, _, _ => fail
  | n + 1, body, next => do
    match ← stmt n body with
    | .ret v => pure (.ret v)
    | .next (.c v) => bif v == 0 then pure (.next (cst 1)) else do let _ ← expr n next; loop n body next
    | .next live => branch live (do let _ ← expr n next; loop n body next) (pure (.next (cst 1))) (joinOut live)
termination_by structural n => n

/-- One turn that is due, from a counter at node `m`. -/
def turn : Nat → Code → Code → Nat → Nat → SM Unit
  | 0, _, _, _, _ => fail
  | n + 1, b, next, i, m => do
    match ← stmt n b with
    | .next live => check (live == cst 1)
    | _ => fail
    let _ ← expr n next
    let v ← some? (← peek (getP · (.var i)))
    check (← lift fun _ => do same v.v (← op .add (.n m) (cst 1)))
termination_by structural n => n

/-- One turn, due or not. -/
def once : Nat → Code → Code → Code → Nat → Nat → Option Place → SM Unit
  | 0, _, _, _, _, _, _ => fail
  | n + 1, c, b, next, i, m, lim => do
    match ← some? (cond (← asked (expr n c))), lim with
    | .inl true, _ => turn n b next i m
    | .inr (due, false), some x => do
      let a ← some? (← peek (getP · x))
      need (limitOk · i m x)
      check (← lift fun _ => do same due (← op .ltu (.n m) a.v))
      branch due (turn n b next i m) (pure ()) fun _ _ => pure ()
      need fun s => (getP s x).any (·.v == a.v)
    | _, _ => fail
termination_by structural n => n

def outline : Nat → Code → Code → Code → Nat → SM Out
  | 0, _, _, _, _ => fail
  | n + 1, c, b, next, i => fun s => do
    let count ← countOf s c i
    let inner := sets b (sets next [])
    let ps := candidates E s inner i
    let m := ps.length
    let base := bare s fun x => x == i || inner.contains x || ps.contains (.var x)
    let vals ← getAll s ps
    let lim := limitOf s c i
    guard (pureCode c && s.vars.get i == some (.k 0) && ps.all (·.other i) && Nat.blt 0 count && Nat.ble count top)
    let (_, g) ← once n c b next i m lim (setP (setAll { base with b := Bld.init (m + 1), fault := cst 0 } ps (nodes s ps 0))
      (.var i) ⟨.n m, count - 1, count - 1⟩)
    let now ← getAll g ps
    guard (covers base g)
    let keep := used g.b (g.fault :: changed 0 now) (m + 1)
    let u ← findTurn i keep now g E.turns
    guard (keep.all (Nat.ble · m))
    let (vals, t) ← repeated ⟨u, keep, now⟩ count count vals base
    let t := setAll t ps vals
    let (v, t') ← asked (expr n c) (setP t (.var i) ⟨cst count, count, count⟩)
    guard (v == .k 0)
    pure (.next (cst 1), { t with b := t'.b, fault := t'.fault })
termination_by structural n => n
end
end

end NistP.Edge.Sym
