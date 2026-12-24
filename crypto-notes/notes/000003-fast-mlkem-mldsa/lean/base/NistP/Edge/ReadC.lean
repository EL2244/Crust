import NistP.Edge.Core
import NistP.Edge.Cpp
/-!
# The C parser

From the tokens of a translation unit to a `Program`, for LP64 little-endian targets and the choices of gcc and clang
where the standard leaves them to the compiler.  The parser makes conversions, sizes and offsets explicit, and folds
constants by the semantics of the operators.  It rejects unknown constructs, and text whose result may depend on an
order of evaluation that C does not fix or on objects that change between calls.  Padding is unset memory.

Assumptions: the text compiles; a pointer that a caller passes is aligned for its type, and objects of different
types other than bytes don't overlap (effective types are not modelled); the stack is large enough; the names of
functions are bound to these definitions.
-/
namespace NistP.Edge.C

inductive CT where
  | void
  | int (bits : Nat) (signed : Bool) (other : Bool := false)     -- other: long long
  | ptr (t : CT) | arr (t : CT) (n : Nat) | struct (id : Nat)
  | func (ret params : CT) | nil | cons (a r : CT)
  | const (t : CT)
  deriving DecidableEq, Repr, Inhabited

namespace CT
def bare : CT → CT
  | .const t => t.bare
  | t => t
def isConst : CT → Bool
  | .const _ => true
  | .arr t _ => t.isConst
  | _ => false
def fixed : CT → CT
  | .arr t n => .arr t.fixed n
  | t => .const t.bare
/-- Without qualifiers at the top and on elements. -/
def loose : CT → CT
  | .const t => t.loose
  | .arr t n => .arr t.loose n
  | t => t
def bytes : CT → Bool
  | .const t | .arr t _ => t.bytes
  | .int 8 .. | .void => true
  | _ => false
def list : CT → List CT
  | .cons a r => a :: r.list
  | _ => []
def ty? : CT → Option Ty
  | .const t => t.ty?
  | .int b s _ => some ⟨b, s, !s⟩
  | _ => none
/-- An integer type of other than 64 bits. -/
def narrow (t : CT) : Bool := t.ty?.any (·.bits != 64)
def isPtr (t : CT) : Bool := t.bare matches .ptr _
end CT

def i32 : CT := .int 32 true
def u64 : CT := .int 64 false
def U64 : Ty := ⟨64, false, true⟩

structure Layout where
  fields : List (String × CT × Nat)
  size : Nat
  align : Nat
  parts : List (Nat × Nat)          -- the scalars: offset and size
  pointers : Bool
  deriving Inhabited

abbrev Layouts := Array Layout

def CT.size (l : Layouts) : CT → Option Nat
  | .int b .. => some (b / 8)
  | .ptr _ => some 8
  | .arr t n => (t.size l).map (n * ·)
  | .struct i => l[i]?.map (·.size)
  | .const t => t.size l
  | _ => none
def CT.align (l : Layouts) : CT → Nat
  | .arr t _ | .const t => t.align l
  | .struct i => (l[i]?.map (·.align)).getD 1
  | t => (t.size l).getD 1
def CT.pointers (l : Layouts) : CT → Bool
  | .ptr _ => true
  | .arr t _ | .const t => t.pointers l
  | .struct i => l[i]?.any (·.pointers)
  | _ => false
def CT.parts (l : Layouts) : CT → List (Nat × Nat)
  | .arr t n => let (p, s) := (t.parts l, (t.size l).getD 0)
    (List.range n).flatMap fun i => p.map fun x => (s * i + x.1, x.2)
  | .struct i => (l[i]?.map (·.parts)).getD []
  | .const t => t.parts l
  | t => [(0, (t.size l).getD 0)]

/-- A pointer, at any depth, to what is aligned to more than 8. -/
def CT.toWide (l : Layouts) : CT → Bool
  | .ptr t => t.loose.align l > 8 || t.toWide l
  | .const t | .arr t _ => t.toWide l
  | .func a b | .cons a b => a.toWide l || b.toWide l
  | _ => false

inductive Entry where
  | var (x decl : Nat) (t : CT)
  | obj (x : Nat) (t : CT)          -- x points to it
  | glob (g : Nat) (t : CT)
  | func (t : CT)
  | type (t : CT)
  | num (n : Nat)
  deriving Inhabited

inductive Place where
  | val | var (x decl : Nat)
  | mem (whole : Bool)              -- the code is the address; whole: of an object, not of a part
  deriving Inhabited

structure E where
  ty : CT
  code : Code
  place : Place := .val
  test : Option Code := none        -- where only the truth value is used
  drop : Option Code := none        -- where the value is not used
  bool : Bool := false              -- 0 or 1
  member : Bool := false
  passing : Bool := false           -- in an object without a name, to which no pointer is kept
  deriving Inhabited

structure Param where
  name : Option Tok
  ty : CT
  deriving Inhabited

structure Declarator where
  name : Option Tok := none
  wrap : CT → CT := id
  params : Option (List Param) := none
  deriving Inhabited

structure Spec where
  ty : CT
  storage : String
  align : Nat
  deriving Inhabited

structure S where
  pos : Nat := 0
  names : Std.HashMap String Entry := {}
  here : List String := []
  layouts : Layouts := #[]
  data : Array (Nat × List Init) := #[]
  funcs : Array (String × Func) := #[]
  touches : Std.HashMap String (Bool × Bool) := {}                -- reads memory, writes memory
  slots : Nat := 0                  -- variables of the function
  decls : Nat := 0
  taken : List Nat := []            -- declarations whose address is taken
  found : List Nat := []
  ret : CT := .void
  inside : Bool := false
  statics : List String := []
  varies : Bool := false            -- an expression names more than constants
  temps : List (Nat × Nat × Nat) := []      -- objects without a name: variable, size, alignment
  inLoop : Bool := false

structure Input where
  toks : Array Tok
  switches : List String

abbrev P := ReaderT Input (StateT S (Except String))

def peek (k := 0) : P Tok := do pure ((← read).toks.getD ((← get).pos + k) { kind := .sign, text := "" })
def fail {α : Type} (msg : String) : P α := do
  let p := (← get).pos
  throw s!"{msg}, near: {spell ((← read).toks.extract (p - 8) (p + 8)).toList}"
def next : P Tok := do let t ← peek; modify fun s => { s with pos := s.pos + 1 }; pure t
def at' (s : String) (k := 0) : P Bool := do let t ← peek k; pure (t.text == s && (t.kind == .sign || t.kind == .id))
def accept (s : String) : P Bool := do if ← at' s then discard next; pure true else pure false
def expect (s : String) : P Unit := do unless ← accept s do fail s!"{s} expected"
def sure {α : Type} (o : Option α) (msg : String) : P α := match o with | some a => pure a | none => fail msg
def sizeOf' (t : CT) : P Nat := do sure (t.size (← get).layouts) "a type without a size"
def fresh : P Nat := modifyGet fun s => (s.slots, { s with slots := s.slots + 1 })

def declare (x : Tok) (e : Entry) : P Unit := do
  if x.kind != .id || keywords.contains x.text || (if (← get).inside then reserved x.text else reservedAtTop x.text) && !x.sys then fail s!"the name {x.text}"
  if (← get).here.contains x.text then fail s!"{x.text} is declared twice"
  modify fun s => { s with names := s.names.insert x.text e, here := if s.inside then x.text :: s.here else [] }

def within {α : Type} (p : P α) : P α := do
  let s ← get
  modify ({ · with here := [] })
  let r ← p
  modify ({ · with names := s.names, here := s.here })
  pure r

/-! ## Effects -/

structure Fx where
  reads : List Nat := []
  writes : List Nat := []
  loads : Bool := false
  stores : Bool := false
  direct : Bool := false      -- a store that is not inside a call
  calls : Bool := false

def Fx.add (a b : Fx) : Fx := ⟨a.reads ++ b.reads, a.writes ++ b.writes, a.loads || b.loads, a.stores || b.stores, a.direct || b.direct, a.calls || b.calls⟩

/-- The address lies in an object without a name, which only the expression that fills it uses. -/
def nameless (k : Std.HashMap String (Bool × Bool)) : Code → Bool
  | .get x => k.contains s!"#{x}"
  | .step _ _ p (.num _) => nameless k p
  | _ => false

def effects (k : Std.HashMap String (Bool × Bool)) : Code → Fx
  | .get x => { reads := [x] }
  | .set x e => (effects k e).add { writes := [x] }
  | .cast _ _ a | .ret a => effects k a
  | .load _ a => (effects k a).add { loads := true }
  | .alloca a => (effects k a).add { stores := true, direct := true }
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b => (effects k a).add (effects k b)
  | .store _ a b => ((effects k a).add (effects k b)).add { stores := !nameless k a, direct := !nameless k a }
  | .ite a b c => (effects k a).add ((effects k b).add (effects k c))
  | .copy _ a b c | .fill a b c => ((effects k a).add ((effects k b).add (effects k c))).add { loads := true, stores := !nameless k a }
  | .call f a =>
    let t := match f with | .fn f => k.getD f (true, true) | _ => (true, true)
    ((effects k f).add (effects k a)).add { loads := t.1, stores := t.2, calls := true }
  | _ => {}

def fx (c : Code) : P Fx := do pure (effects (← get).touches c)

/-- Whether the code may store outside the objects of its own scopes. -/
def storesOut (k : Std.HashMap String (Bool × Bool)) (own : List Nat) : Code → Bool
  | .store _ a b => !rooted own a || storesOut k own a || storesOut k own b
  | .copy _ d s n | .fill d s n => !rooted own d || storesOut k own d || storesOut k own s || storesOut k own n
  | .alloca a => storesOut k own a
  | .call f a => (match f with | .fn f => (k.getD f (true, true)).2 | _ => true) || storesOut k own a
  | .set _ a | .cast _ _ a | .ret a | .load _ a => storesOut k own a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b => storesOut k own a || storesOut k own b
  | .ite a b c => storesOut k own a || storesOut k own b || storesOut k own c
  | _ => false
where
  rooted (own : List Nat) : Code → Bool
    | .get x => own.contains x
    | .step _ _ p _ | .narrow p _ => rooted own p
    | _ => false

def objects : Code → List Nat
  | .scope x a _ b => x :: objects a ++ objects b
  | .set _ a | .cast _ _ a | .ret a | .load _ a | .alloca a => objects a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .store _ a b | .call a b => objects a ++ objects b
  | .ite a b c | .copy _ a b c | .fill a b c => objects a ++ objects b ++ objects c
  | _ => []

def still (c : Code) : P Unit := do
  let x ← fx c
  if x.stores || !x.writes.isEmpty then fail "an effect where the code is repeated or unordered"

/-- The two may be evaluated in either order. -/
def unordered (a b : Code) : P Unit := do
  let (x, y) := (← fx a, ← fx b)
  let clash (x y : Fx) := x.writes.any (fun v => y.reads.contains v || y.writes.contains v) || x.stores && (y.loads || y.stores)
  if clash x y || clash y x then fail "the order of evaluation matters"

/-! ## Values and conversions -/

def seqs (l : List Code) : Code :=
  let rec go : Nat → List Code → Code
    | _, [] => .unset
    | _, [c] => c
    | 0, c :: _ => c
    | n + 1, l@(c :: r) => if l.length ≤ 16 then .seq c (go n r) else .seq (go n (l.take (l.length / 2))) (go n (l.drop (l.length / 2)))
  let l := l.filter (· != .unset)
  go l.length l

/-- `p + i`; two steps by constants that are not negative are one. -/
def stepBy (n : Int) (t : Ty) : Code → Code → Code
  | .step m s p (.num a), .num b =>
    if m = n ∧ 0 ≤ s.val a ∧ 0 ≤ t.val b ∧ s.val a + t.val b < 2 ^ 63 then .step n U64 p (.num (s.val a + t.val b).toNat)
    else .step n t (.step m s p (.num a)) (.num b)
  | p, i => .step n t p i
def shift (p : Code) (off : Nat) : Code := if off = 0 then p else stepBy 1 U64 p (.num off)
def castTo (s t : Ty) : Code → Code
  | .num n => .num (t.pat (s.val n))
  | c => if s.bits = t.bits ∧ s.signed = t.signed then c else .cast s t c
def op (o : Op) (t : Ty) : Code → Code → Code
  | .num a, .num b => ((o.eval t a b).map .num).getD (.bin o t (.num a) (.num b))
  | a, b => .bin o t a b
def choice : Code → Code → Code → Code
  | .num n, a, b => if n ≠ 0 then a else b
  | c, a, b => .ite c a b

def intTy (t : CT) : P Ty := sure t.ty? "an integer is expected"

/-- The value of an expression: arrays and functions become pointers, objects are read. -/
def value (e : E) : P E := do
  match e.ty.bare, e.place with
  | .func .., _ => pure { ty := .ptr e.ty, code := e.code }
  | .arr t _, .mem whole =>
    if e.passing then fail "a pointer into an object without a name"
    pure { ty := .ptr t, code := ← if whole then pure e.code else do pure (.narrow e.code (.num (← sizeOf' e.ty))) }
  | .struct _, _ | _, .val => pure e
  | t, .var x _ => pure { ty := t, code := .get x }
  | t, .mem _ =>
    if (← fx e.code).direct then fail "a store in the address of a read"
    pure { ty := t, code := .load (← sizeOf' t) e.code }

def isNull (e : E) : Bool := e.code == .num 0 && (e.ty.ty?.isSome || e.ty.bare == .ptr .void)

/-- As by assignment, or by a cast. -/
def convert (t : CT) (e : E) (cast := false) : P Code := do
  let e ← value e
  match t.bare, e.ty.bare with
  | .int .., .int .. => pure (castTo (← intTy e.ty) (← intTy t) e.code)
  | .ptr a, .ptr b =>
    if isNull e then return e.code
    if b.isConst && !a.isConst then fail "const is dropped"
    let l := (← get).layouts
    -- structures are storage that routines read and write, and these state their own alignments
    if let (.struct _, .struct _) := (a.bare, b.bare) then if cast && !a.pointers l && !b.pointers l && a.align l ≤ b.align l then return e.code
    unless a.loose == b.loose || !(a matches .func ..) && !(b matches .func ..) && a.bytes && (cast || a.bare == .void || b.bare == .void) do
      fail "pointers to different types"
    if a.loose != b.loose && b.pointers l then fail "the bytes of a pointer"
    pure e.code
  | .ptr _, .int .. => if isNull e then pure e.code else fail "an integer as a pointer"
  | _, _ => fail "conversion"

def promote (e : E) : P E := do
  let e ← value e
  if (← intTy e.ty).bits < 32 then pure { ty := i32, code := ← convert i32 e } else pure e

/-- The usual arithmetic conversions. -/
def common (a b : E) : P (CT × Code × Code) := do
  let (u, v) := ((← promote a).ty, (← promote b).ty)
  let (s, t) := (← intTy u, ← intTy v)
  let r := if s.bits > t.bits || s.bits == t.bits && !s.signed then u else v
  pure (r, ← convert r a, ← convert r b)

def truth (e : E) : P Code := do
  if let some c := e.test then return c
  let e ← value e
  unless e.ty.isPtr || e.ty.ty?.isSome do fail "a condition is expected"
  pure e.code
def zeroOne (e : E) : P Code := do if e.bool then pure e.code else pure (choice (← truth e) (.num 1) (.num 0))

/-- A new object without a name, which lasts as long as the call of the function. -/
def temporary (t : CT) : P Nat := do
  unless (← get).inside do fail "a structure without a name"
  let (x, n) := (← fresh, ← sizeOf' t)
  modify fun s => { s with temps := (x, n, t.align s.layouts) :: s.temps, touches := s.touches.insert s!"#{x}" (false, false) }
  pure x

/-- An initialiser leaves padding unspecified. -/
def unpadded (t : CT) : P Unit := do
  unless ((t.parts (← get).layouts).map (·.2)).sum == (← sizeOf' t) do fail "padding in an object with an initialiser"

def dropped (e : E) : P Code := do
  if let some c := e.drop then return c
  match e.place, e.ty.bare with
  | .mem _, .int .. | .mem _, .ptr _ => fail "a value is read and dropped"
  | _, _ => (·.code) <$> value e

def operators : List (String × Nat × Op) :=
  [("|", 3, .or), ("^", 4, .xor), ("&", 5, .and), ("==", 6, .eq), ("!=", 6, .ne), ("<", 7, .lt), ("<=", 7, .le), (">", 7, .gt),
   (">=", 7, .ge), ("<<", 8, .shl), (">>", 8, .shr), ("+", 9, .add), ("-", 9, .sub), ("*", 10, .mul), ("/", 10, .div), ("%", 10, .mod)]

def arith (o : Op) (a b : E) : P E := do
  let (a, b) := (← value a, ← value b)
  unordered a.code b.code
  match a.ty.bare, b.ty.bare with
  | .ptr t, _ =>
    unless o == .add || o == .sub do fail "an operator on pointers"
    let (n, i) := (← sizeOf' t, ← promote b)
    pure { ty := a.ty, code := stepBy (if o == .add then n else -n) (← intTy i.ty) a.code i.code }
  | _, _ =>
    if o == .shl || o == .shr then
      let (a, b) := (← promote a, ← promote b)
      return { ty := a.ty, code := op o (← intTy a.ty) a.code b.code }
    let (t, x, y) ← common a b
    let cmp := [.eq, .ne, .lt, .le, .gt, .ge].contains o
    pure { ty := if cmp then i32 else t, code := op o (← intTy t) x y, bool := cmp }

def deref (p : E) : P E := do
  let p ← value p
  let .ptr t := p.ty.bare | fail "a pointer is expected"
  if t.bare == .void then fail "void is read"
  pure { ty := t, code := p.code, place := if t matches .func .. then .val else .mem false }

def member (s : E) (x : String) : P E := do
  let (.struct i, .mem _) := (s.ty.bare, s.place) | fail "a structure is expected"
  let (t, off) ← sure (((← get).layouts[i]?).bind (·.fields.lookup x)) "no such member"
  pure { ty := if s.ty.isConst then t.fixed else t, code := shift s.code off, place := .mem false, member := true, passing := s.passing }

/-- Puts `r` into the variable or at the address, with no check of the order of evaluation. -/
def putValue (t : CT) (place : Place) (addr : Code) (r : E) : P Code := do
  match t.bare, place with
  | .struct _, _ | .arr .., _ => fail "assignment"
  | _, .var x _ => .set x <$> convert t r
  | _, .mem _ => do pure (.store (← sizeOf' t) addr (← convert t r))
  | _, _ => fail "assignment"

/-- `l = r`, or `l = l o r`; with `old` the value is that before. -/
def assignTo (l : E) (o : Option Op) (r : E) (old := false) : P E := do
  if l.ty.isConst then fail "assignment"
  let y ← fx (← value r).code
  match l.place with
  | .var x _ => if y.writes.contains x then fail "a variable changes twice"
  | .mem _ =>
    unordered l.code (← value r).code
    if y.direct || (← fx l.code).direct || o.isSome && y.stores then fail "an object may change twice"
    let w ← fx l.code
    if o.isSome && (w.stores || w.calls || !w.writes.isEmpty) then fail "an effect in an address that is used twice"
  | _ => fail "assignment"
  let new ← match o with | some o => arith o l r | none => pure r
  let code ← putValue l.ty l.place l.code new
  if !old then return { ty := l.ty.bare, code }
  let t ← fresh
  pure { ty := l.ty.bare, code := .seq (.set t (← value l).code) (.seq code (.get t)), drop := code }

def addData (align : Nat) (d : List Init) : P Nat :=
  modifyGet fun s => (s.data.size, { s with data := s.data.push (align, d) })

def literal (s : String) : P E := do
  let (n, dec, suffix) ← sure (number s) "number"
  let u := suffix == "u"
  let kinds := [(32, true, !u), (32, false, u || !dec), (64, true, !u), (64, false, u || !dec)]
  let (b, sg, _) ← sure (kinds.find? fun (b, sg, ok) => ok && n < 2 ^ (b - sg.toNat)) "a number is too large"
  pure { ty := .int b sg, code := .num n }

def constant (e : E) : P Nat := do
  let e ← promote e
  let .num n := e.code | fail "a constant is expected"
  if (← intTy e.ty).val n < 0 then fail "a negative constant" else pure n

/-- Functions of the system that are operations of the language. -/
def builtin (f : String) (a : List Code) : Option Code :=
  match f, a with
  | "memcpy", [d, s, n] => some (.copy false d s n)
  | "memmove", [d, s, n] => some (.copy true d s n)
  | "memset", [d, v, n] => some (.fill d v n)
  | "__builtin_alloca", [n] => some (.alloca n)
  | "__builtin_ctzll", [x] => some (.bin .ctz U64 x (.num 0))
  | _, _ => none

def callOf (f : E) (args : List E) : P E := do
  let f ← value f
  let .ptr (.func ret ps) := f.ty.bare | fail "a function is expected"
  unless args.length == ps.list.length do fail "the number of arguments"
  if ret matches .struct _ then fail "a structure is returned"
  let a ← (ps.list.zip args).mapM fun (p, e) => do
    let .struct _ := p.bare | convert p e
    -- by its address; the function begins with a copy
    unless (e.place matches .mem _) && e.ty.bare == p.bare do fail "a structure is expected"
    pure e.code
  let whole := (ps.list.zip a).map fun (p, c) => if p.bare matches .struct _ then .load 1 c else c
  for (x, i) in (f.code :: whole).zipIdx do for y in whole.drop i do unordered x y
  if let .fn name := f.code then if let some c := builtin name a then return { ty := ret, code := c }
  pure { ty := ret, code := .call f.code (a.foldr .arg .nil) }

/-! ## Syntax -/

/-- The parsers, one level deeper. -/
structure Rec where
  expr : P E
  assign : P E
  cond : P E
  binary : Nat → P E
  unary : P E
  spec : P Spec
  declarator : P Declarator
  init : CT → Nat → P (List (Nat × CT × E))     -- places with their values
  stmt : P Code

def typeWords : List String := ["void", "char", "short", "int", "long", "signed", "unsigned"]

def startsType (k := 0) : P Bool := do
  let t ← peek k
  pure (t.kind == .id && (typeWords.contains t.text ||
    ["const", "struct", "enum", "static", "typedef", "inline", "__attribute__"].contains t.text ||
    (← get).names[t.text]? matches some (.type _)))

section
variable (R : Rec)

/-- The alignment; the other attributes that are accepted do not affect the semantics. -/
def attributes : P Nat := do
  let mut r := 0
  for _ in [0:16] do
    unless ← accept "__attribute__" do break
    expect "("; expect "("
    for _ in [0:16] do
      let a := (← next).text
      if a == "aligned" then
        expect "("; let n ← constant (← R.cond); expect ")"
        unless [8, 16, 32, 64].contains n do fail a
        r := max r n
      else if a == "zero_call_used_regs" then
        expect "("; unless (← next).kind == .str do fail a
        expect ")"
      else unless ["noinline", "always_inline", "unused"].contains a do fail s!"the attribute {a}"
      unless ← accept "," do break
    expect ")"; expect ")"
  pure r

def typeName : P CT := do
  let s ← R.spec
  let d ← R.declarator
  unless s.storage == "" && s.align == 0 && d.name.isNone do fail "type name"
  pure (d.wrap s.ty)

/-- A structure without a tag. -/
def structure' : P CT := do
  expect "{"
  if (← get).inside then fail "a structure is defined here"
  let mut l : Layout := ⟨[], 0, 1, [], false⟩
  for _ in [0:256] do
    if ← accept "}" then
      if l.fields.isEmpty then fail "an empty structure"
      if ← at' "__attribute__" then fail "attribute of a structure"
      let done := { l with size := (l.size + l.align - 1) / l.align * l.align }
      return ← modifyGet fun s => (.struct s.layouts.size, { s with layouts := s.layouts.push done })
    let s ← R.spec
    for _ in [0:64] do
      let d ← R.declarator
      let (some x, t) := (d.name, d.wrap s.ty) | fail "member"
      unless s.storage == "" && !reserved x.text && (l.fields.lookup x.text).isNone do fail "member"
      let ls := (← get).layouts
      let (n, a) := (← sizeOf' t, max s.align (t.align ls))
      let off := (l.size + a - 1) / a * a
      if t.toWide ls then fail "member"
      l := ⟨l.fields ++ [(x.text, t, off)], off + n, max l.align a, l.parts ++ (t.parts ls).map (fun p => (off + p.1, p.2)), l.pointers || t.pointers ls⟩
      unless ← accept "," do break
    expect ";"
  fail "structure"

def specifiers : P Spec := do
  let mut words : List String := []
  let mut named : Option CT := none
  let mut (storage, fixed, align) := ("", false, 0)
  for _ in [0:32] do
    let t ← peek
    if t.kind != .id then break
    if t.text == "__attribute__" then align := max align (← attributes R)
    else if typeWords.contains t.text then words := (← next).text :: words
    else if ["static", "typedef"].contains t.text then
      if storage != "" then fail "storage"
      storage := (← next).text
    else if ← accept "const" then fixed := true
    else if ← accept "inline" then unless storage == "static" do fail "inline without static before it"
    else if named.isSome || !words.isEmpty then break
    else if ← accept "struct" then named := some (← structure' R)
    else if ← accept "enum" then
      expect "{"
      let mut n := 0
      for _ in [0:256] do
        let x ← next
        if ← accept "=" then n ← constant (← R.cond)
        unless n < 2 ^ 31 do fail "enum"
        declare x (.num n)
        n := n + 1
        let more ← accept ","
        if ← accept "}" then break
        unless more do fail "enum"
      unless ← at' ";" do fail "enum"
      named := some .void
    else if let some (.type u) := (← get).names[t.text]? then discard next; named := some u
    else break
  let sign := words.filter (["signed", "unsigned"].contains ·)
  let signed := sign != ["unsigned"]
  let t ← match named, (words.filter (!["signed", "unsigned"].contains ·)).mergeSort, sign.length with
    | some t, [], 0 => pure t
    | none, ["void"], 0 => pure .void
    | none, ["char"], 0 => fail "plain char"      -- signed on some platforms and unsigned on others
    | none, [], 0 | _, _, _ + 2 => fail "type"
    | none, ["char"], _ => pure (.int 8 signed)
    | none, ["short"], _ | none, ["int", "short"], _ => pure (.int 16 signed)
    | none, [], _ | none, ["int"], _ => pure (.int 32 signed)
    | none, ["long"], _ | none, ["int", "long"], _ => pure (.int 64 signed)
    | none, ["long", "long"], _ | none, ["int", "long", "long"], _ => pure (.int 64 signed true)
    | _, _, _ => fail "type"
  pure ⟨if fixed then t.fixed else t, storage, align⟩

def parameters : P (List Param) := do
  if (← at' "void") && (← at' ")" 1) then discard next; discard next; return []
  let mut ps := []
  let start := (← get).pos
  for _ in [0:32] do
    let s ← R.spec
    let d ← R.declarator
    unless s.storage == "" && s.align == 0 do fail "parameter"
    let p : Param := ⟨d.name, match d.wrap s.ty with | .arr u _ => .ptr u | t => t⟩
    unless p.ty.isPtr || p.ty.ty?.isSome || (p.ty.bare matches .struct _) do fail "the type of a parameter"
    if let some x := p.name then modify fun s => { s with names := s.names.insert x.text (.var 0 0 p.ty) }
    ps := ps ++ [p]
    unless ← accept "," do break
  expect ")"
  if ((← read).toks.extract start (← get).pos).any (·.text == "{") then fail "parameter"
  pure ps

def declarator : P Declarator := do
  let mut stars : CT → CT := id
  for _ in [0:32] do
    let f := stars
    if ← accept "*" then stars := fun t => .ptr (f t)
    else if ← accept "const" then stars := fun t => (f t).fixed
    else break
  let name ← if (← peek).kind == .id && !(← at' "__attribute__") then some <$> next else pure none
  let mut params := none
  let mut suffix : CT → CT := id
  for k in [0:8] do
    let f := suffix
    if ← accept "[" then
      let before := (← get).varies
      modify ({ · with varies := false })
      let n ← constant (← R.assign)
      expect "]"
      if n = 0 || (← get).varies then fail "a length that is no constant for C"
      modify ({ · with varies := before })
      suffix := fun t => f (.arr t n)
    else if ← accept "(" then
      let ps ← within (parameters R)
      if k = 0 then params := some ps
      suffix := fun t => f (.func t.bare (ps.foldr (fun p r => .cons p.ty.bare r) .nil))
    else break
  pure { name, params, wrap := fun t => suffix (stars t) }

def primary : P E := do
  let t ← peek
  match t.kind with
  | .num => discard next; literal t.text
  | .id =>
    discard next
    unless (← get).names[t.text]? matches some (.num _) do modify ({ · with varies := true })
    match (← get).names[t.text]? with
    | some (.var x d ty) => pure { ty, code := .stop, place := .var x d }
    | some (.obj x ty) => pure { ty, code := .get x, place := .mem true }
    | some (.glob g ty) => pure { ty, code := .glob g, place := .mem true }
    | some (.func ty) => pure { ty, code := .fn t.text }
    | some (.num n) => pure { ty := i32, code := .num n }
    | _ => fail s!"unknown name {t.text}"
  | _ => expect "("; let e ← R.expr; expect ")"; pure e

def one : E := { ty := i32, code := .num 1 }

def postfix' : P E := do
  let mut e ← primary R
  for _ in [0:64] do
    if ← accept "[" then
      let i ← R.expr
      expect "]"
      unless (← value e).ty.isPtr do fail "index"
      e ← deref (← arith .add e i)
    else if ← accept "(" then
      let mut args := []
      for _ in [0:32] do
        if ← at' ")" then break
        args := args ++ [← R.assign]
        unless ← accept "," do break
        if ← at' ")" then fail "argument"
      expect ")"
      e ← callOf e args
    else if ← accept "." then e ← member e (← next).text
    else if ← accept "->" then e ← member (← deref e) (← next).text
    else if ← accept "++" then e ← assignTo e (some .add) one true
    else if ← accept "--" then e ← assignTo e (some .sub) one true
    else return e
  fail "expression"

def unary : P E := do
  if ← accept "__builtin_offsetof" then
    expect "("
    let .struct i := (← typeName R).bare | fail "offsetof"
    expect ","
    let x ← next
    let (_, off) ← sure (((← get).layouts[i]?).bind (·.fields.lookup x.text)) "offsetof"
    expect ")"
    return { ty := u64, code := .num off }
  if (← at' "(") && (← startsType 1) then
    expect "("; let t ← typeName R; expect ")"
    if (t matches .struct _) && (← at' "{") then
      let x ← temporary t
      unpadded t
      let given ← R.init t 0
      for g in given do still (← value g.2.2).code
      if (← at' "." ) || (← at' "[") then fail "a literal with a suffix"
      let puts ← given.mapM fun (o, u, e) => putValue u (.mem false) (shift (.get x) o) e
      return { ty := t, code := seqs (.fill (.get x) (.num 0) (.num (← sizeOf' t)) :: puts ++ [.get x]), place := .mem false, passing := true }
    let e ← R.unary
    if t == .void then return { ty := .void, code := ← dropped e }
    return { ty := t.bare, code := ← convert t e true }
  if ← accept "sizeof" then
    let s ← get
    let t ← if (← at' "(") && (← startsType 1) then do expect "("; let t ← typeName R; expect ")"; pure t else (·.ty) <$> R.unary
    modify fun u => { s with pos := u.pos }      -- the operand is not evaluated
    return { ty := u64, code := .num (← sizeOf' t) }
  if ← accept "*" then return ← deref (← R.unary)
  if ← accept "&" then
    let e ← R.unary
    if e.passing then fail "a pointer into an object without a name"
    match e.place, e.code with
    | .var _ d, _ =>
      modify fun s => { s with found := d :: s.found }
      return { ty := .ptr e.ty, code := .stop }
    | .mem _, c => return { ty := .ptr e.ty, code := ← if e.member then do pure (.narrow c (.num (← sizeOf' e.ty))) else pure c }
    | _, _ => fail "address"
  if ← accept "!" then
    return ← arith .eq (← R.unary) { ty := i32, code := .num 0 }
  if ← accept "-" then
    let e ← promote (← R.unary)
    return { ty := e.ty, code := op .sub (← intTy e.ty) (.num 0) e.code }
  if ← accept "~" then
    let e ← promote (← R.unary)
    let t ← intTy e.ty
    return { ty := e.ty, code := op .xor t e.code (.num (2 ^ t.bits - 1)) }
  postfix' R

def picked : Code → Code → Code → Code
  | .num n, a@(.num _), b@(.num _) => if n != 0 then a else b
  | c, a, b => choice c a b

def binary (least : Nat) : P E := do
  let mut a ← R.unary
  for _ in [0:2 ^ 16] do
    let t ← peek
    if t.kind != .sign then break
    if t.text == "||" && least ≤ 1 || t.text == "&&" && least ≤ 2 then
      discard next
      let b ← R.binary (if t.text == "||" then 2 else 3)
      let join (c x : Code) := picked c (if t.text == "||" then .num 1 else x) (if t.text == "||" then x else .num 0)
      a := { ty := i32, code := join (← truth a) (← zeroOne b), test := join (← truth a) (← truth b), bool := true }
    else
      let some (level, o) := operators.lookup t.text | break
      if level < least then break
      discard next
      a ← arith o a (← R.binary (level + 1))
  pure a

def conditional : P E := do
  let c ← R.binary 1
  unless ← accept "?" do return c
  let c ← truth c
  let a ← value (← R.expr)
  expect ":"
  let b ← value (← R.cond)
  if a.ty.isPtr || b.ty.isPtr then
    let t := if isNull a then b.ty else if isNull b || !(b.ty.bare matches .ptr (.const _)) then a.ty else b.ty
    if !isNull a && !isNull b && (a.ty.bare == .ptr .void) != (b.ty.bare == .ptr .void) then fail "pointers to different types"
    return { ty := t, code := choice c (← convert t a) (← convert t b) }
  let (t, x, y) ← common a b
  pure { ty := t, code := picked c x y }

def assignment : P E := do
  let l ← R.cond
  let t ← peek
  if t.kind != .sign || !t.text.endsWith "=" then return l
  discard next
  assignTo l ((operators.lookup (t.text.dropEnd 1).toString).map (·.2)) (← R.assign)

def expression : P E := do
  let a ← R.assign
  unless ← accept "," do return a
  let a ← dropped a
  let b ← R.expr
  let v ← value b
  if v.ty.bare matches .struct _ then fail "comma"
  pure { ty := v.ty, code := .seq a v.code, drop := some (.seq a (← dropped b)) }

def initialiser (t : CT) (off : Nat) : P (List (Nat × CT × E)) := do
  let inner (parts : Nat → Option (CT × Nat)) : P (List (Nat × CT × E)) := do
    expect "{"
    let mut r := #[]
    for i in [0:2 ^ 20] do
      let (u, o) ← sure (parts i) "too many values"
      r := r ++ (← R.init u (off + o))
      let more ← accept ","
      if ← accept "}" then return r.toList
      unless more do break
    fail "initialiser"
  match t.bare with
  | .arr u n => let s ← sizeOf' u; inner fun i => if i < n then some (u, s * i) else none
  | .struct i => let l := (((← get).layouts[i]?).map (·.fields)).getD []; inner fun k => l[k]?.map (·.2)
  | _ => pure [(off, t, ← R.assign)]

def constData (t : CT) (given : List (Nat × CT × E)) : P (List Init) := do
  let mut out := #[]
  let mut rest := given
  let mut pos := 0
  for (o, n) in t.parts (← get).layouts do
    if pos < o then out := out.push (.pad (o - pos))
    pos := o + n
    let mut v := Val.int 0
    if let (o', u, e) :: r := rest then
      if o' = o then
        rest := r
        v ← match ← convert u e with
          | .num x => pure (.int x)
          | .fn f => pure (.fn f)
          | _ => fail "a constant is expected"
    out := out.push (Init.val n v)
  unless rest.isEmpty do fail "initialiser"
  let size ← sizeOf' t
  pure (if pos < size then out.push (.pad (size - pos)) else out).toList

/-- A statement, or the beginning of an object that lasts to the end of the block. -/
inductive Item where
  | code (c : Code)
  | object (x : Nat) (n : Code) (align : Nat)

def assemble (items : List Item) : Code :=
  seqs (items.foldr (fun i (r : List Code) => match i with
    | .code c => c :: r
    | .object x n a => [.scope x n a (seqs r)]) [])

/-- Compilers know functions of the C library by their names, unless these are static. -/
def declareFunc (x : Tok) (t : CT) (storage : String) : P Unit := do
  if (← get).inside then fail "a function is declared in a function"
  unless x.sys || storage == "static" || x.text.startsWith "fastpq" do fail s!"the name {x.text}"
  if storage == "static" then modify fun s => { s with statics := x.text :: s.statics }
  if let some old := (← get).names[x.text]? then
    let .func u := old | fail s!"{x.text} is declared twice"
    unless u == t do fail s!"{x.text} has two types"
  declare x (.func t)

/-- One declarator of a declaration that defines no function. -/
def declaration (s : Spec) (d : Declarator) : P (List Item) := do
  let x ← sure d.name "a name is expected"
  let al ← attributes R
  let t := d.wrap s.ty
  let inside := (← get).inside
  if !inside && !(t matches .func ..) && (← get).names.contains x.text then fail s!"{x.text} is declared twice"
  if s.storage == "typedef" then
    unless s.align = 0 && al = 0 && !inside do fail "typedef"
    declare x (.type t)
    return []
  if t matches .func .. then
    declareFunc x t s.storage; return []
  let align := max (max al s.align) (t.align (← get).layouts)
  if [al, s.align].any fun a => a ≠ 0 && a < align then fail "aligned"
  if s.storage == "static" then
    unless t.isConst do fail "a static object that may change"
    declare x (.type .nil)
    let given ← if ← accept "=" then R.init t 0 else pure []
    let g ← addData align (← constData t given)
    modify fun s => { s with names := s.names.insert x.text (.glob g t) }
    return []
  unless inside do fail "an object outside a function that may change"
  let decl ← modifyGet fun s => (s.decls, { s with decls := s.decls + 1 })
  let slot ← fresh
  if !(t.bare matches .arr ..) && !(t.bare matches .struct _) && !(← get).taken.contains decl then
    discard (sizeOf' t)
    declare x (.var slot decl t)
    let clear := [Item.code (.set slot .unset)]
    unless ← accept "=" do return clear
    let e ← R.assign
    let c ← putValue t (.var slot decl) .stop e
    return (if (← fx c).reads.contains slot then clear else []) ++ [.code c]
  declare x (.obj slot t)
  unless ← accept "=" do return [.object slot (.num (← sizeOf' t)) align]
  let given ← R.init t 0
  let size ← sizeOf' t
  let covered := (← given.mapM fun g => sizeOf' g.2.1).sum
  let whole := match given with | [(_, u, _)] => u == t | _ => false
  unpadded t
  let zeros := !whole && covered < size
  let given := given.filter fun g => !(zeros && g.2.2.code == .num 0)
  if !whole then for g in given do still (← value g.2.2).code
  let puts ← given.mapM fun (o, u, e) => putValue u (.mem false) (shift (.get slot) o) e
  if ((← fx (seqs (← given.mapM fun g => (·.code) <$> value g.2.2))).reads.contains slot) then
    fail "an object in its own initialiser"
  pure ([.object slot (.num size) align] ++ (if zeros then [.code (.fill (.get slot) (.num 0) (.num size))] else []) ++ puts.map .code)

def declarations : P (List Item) := do
  let s ← R.spec
  if s.ty == .void && (← accept ";") then return []
  let mut r := []
  for _ in [0:256] do
    r := r ++ (← declaration R s (← R.declarator))
    unless ← accept "," do break
  expect ";"
  pure r

def items : P Code := within do
  let mut r := #[]
  for _ in [0:2 ^ 20] do
    if ← accept "}" then return assemble r.toList
    if ← startsType then r := r ++ (← declarations R) else r := r.push (.code (← R.stmt))
  fail "block"

/-- Assembly without instructions: the operands are read, and no value changes. -/
def assembly : P Code := do
  let word (s : String) : P Unit := do unless (← next).text == s!"\"{s}\"" do fail "asm"
  let operand (c : String) : P Code := do
    if (← peek).kind != .str then return .unset
    word c; expect "("
    let e ← R.expr
    expect ")"
    unless c == "r" || (e.place matches .var ..) do fail "asm"
    let v ← value e
    still v.code
    if v.ty.bare matches .struct _ then fail "asm"
    pure v.code
  expect "("; word ""; expect ":"
  let a ← operand "+r"
  let b ← if ← accept ":" then operand "r" else pure .unset
  if ← accept ":" then word "memory"
  expect ")"; expect ";"
  pure (seqs [a, b])

def inLoop (p : P Code) : P Code := do
  let s ← get
  modify ({ · with inLoop := true })
  let c ← p
  modify ({ · with inLoop := s.inLoop })
  pure c

def guarded (c body : Code) : Code := seqs [choice c .unset .brk, body]

def statement : P Code := do
  let test : P Code := do expect "("; let c ← truth (← R.expr); expect ")"; pure c
  if ← accept "{" then return ← items R
  if ← accept ";" then return .unset
  if ← accept "if" then
    let c ← test
    let a ← R.stmt
    return choice c a (← if ← accept "else" then R.stmt else pure .unset)
  if ← accept "while" then
    let c ← test
    return .loop (guarded c (← inLoop R.stmt)) .unset
  if ← accept "for" then
    return ← within do
      expect "("
      let first ← if ← startsType then declarations R else do
        let c ← if ← at' ";" then pure .unset else dropped (← R.expr)
        expect ";"; pure [.code c]
      let c ← if ← at' ";" then pure (.num 1) else truth (← R.expr)
      expect ";"
      let step ← if ← at' ")" then pure .unset else dropped (← R.expr)
      expect ")"
      pure (assemble (first ++ [.code (.loop (guarded c (← inLoop (within R.stmt))) step)]))
  if ← accept "break" then expect ";"; unless (← get).inLoop do fail "break"
                           return .brk
  if ← accept "continue" then expect ";"; unless (← get).inLoop do fail "continue"
                              return .cont
  if ← accept "return" then
    let t := (← get).ret
    if t == .void then expect ";"; return .ret .unset
    let e ← R.expr
    expect ";"
    return .ret (← convert t e)
  if ← accept "__asm__" then
    discard (accept "volatile")
    return ← assembly R
  let c ← dropped (← R.expr)
  expect ";"
  pure c

def definition (x : Tok) (t : CT) (storage : String) (ps : List Param) : P Unit := do
  let .func ret _ := t | fail "function"
  declareFunc x t storage
  -- a caller leaves the upper bits of a narrow argument unspecified; a switch names the parameters whose contracts bound them
  let switches := (← read).switches
  if storage != "static" && ps.any (fun p => p.ty.narrow && !switches.contains ("narrow:" ++ (p.name.map (·.text)).getD "")) then
    fail "a narrow parameter of an external function"
  if (← get).funcs.any (·.1 == x.text) then fail s!"{x.text} is defined twice"
  if ret matches .struct _ then fail "a structure is returned"
  let body (taken : List Nat) : P Code := within do
    modify ({ · with inside := true, taken, found := [], ret, decls := ps.length, slots := 0, temps := [] })
    let xs ← ps.mapM fun p => do discard (sure p.name "a parameter without a name"); fresh
    let mut first := []
    for ((p, x), d) in (ps.zip xs).zipIdx do
      if p.ty.bare matches .struct _ then
        let (y, n) := (← fresh, ← sizeOf' p.ty)
        declare p.name.get! (.obj y p.ty)
        first := first ++ [.object y (.num n) (p.ty.align (← get).layouts), .code (.copy false (.get y) (.get x) (.num n))]
        continue
      if !taken.contains d then declare p.name.get! (.var x d p.ty); continue
      let (y, n) := (← fresh, ← sizeOf' p.ty)
      declare p.name.get! (.obj y p.ty)
      first := first ++ [.object y (.num n) n, .code (.store n (.get y) (.get x))]
    expect "{"
    let c ← items R
    let s ← get
    modify ({ · with inside := false })
    pure (assemble (s.temps.map (fun t => .object t.1 (.num t.2.1) t.2.2) ++ first ++ [.code c]))
  let s ← get
  let mut c ← body []
  let found := (← get).found
  unless found.isEmpty do
    set s
    c ← body found
    unless (← get).found.isEmpty do fail "address"
  let e ← fx c
  modify fun s => { s with funcs := s.funcs.push (x.text, ⟨ps.length, s.slots, c⟩),
                           touches := (s.temps.foldl (fun k t => k.erase s!"#{t.1}") s.touches).insert x.text
                             (e.loads, storesOut s.touches (objects c) c) }

def unit : P Unit := do
  for _ in [0:2 ^ 20] do
    if (← get).pos ≥ (← read).toks.size then return
    let s ← R.spec
    if ← accept ";" then continue
    let d ← R.declarator
    if let (true, some x, some ps) := (← at' "{", d.name, d.params) then
      unless s.align = 0 && s.storage != "typedef" do fail "function"
      definition R x (d.wrap s.ty) s.storage ps
      continue
    discard (declaration R s d)
    for _ in [0:256] do
      unless ← accept "," do break
      discard (declaration R s (← R.declarator))
    expect ";"
end

def parsers : Nat → Rec
  | 0 => let no {α : Type} : P α := fail "nested too deeply"
    ⟨no, no, no, fun _ => no, no, no, no, fun _ _ => no, no⟩
  | n + 1 => let R := parsers n
    ⟨expression R, assignment R, conditional R, binary R, unary R, specifiers R, declarator R, initialiser R, statement R⟩

def named : Code → List String
  | .fn f => [f]
  | .set _ a | .cast _ _ a | .ret a | .load _ a | .alloca a => named a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b | .store _ a b | .call a b => named a ++ named b
  | .ite a b c | .copy _ a b c | .fill a b c => named a ++ named b ++ named c
  | _ => []

structure Reading where
  prog : Program

/-- The first file is the translation unit, the others are the headers that it may include. -/
def reading (switches : List String) (files : List (String × String)) : Except String Reading := do
  let s := (← ((unit (parsers 1000)).run ⟨← tokens files, switches⟩).run {}).2
  let calls := s.funcs.toList.map fun f => (f.1, (named f.2.body).eraseDups)
  unless s.statics.all fun f => (calls.lookup f).isSome do throw "a static function is not defined"
  -- functions that are defined elsewhere take and return integers as whole registers
  for f in (calls.flatMap (·.2)).eraseDups do
    if (calls.lookup f).isNone && f != "memcmp" && !switches.contains "narrow:calls" then
      let some (.func (.func r ps)) := s.names[f]? | throw s!"{f} has no type"
      if r.narrow || ps.list.any (·.narrow) then throw s!"{f} takes or returns a narrow integer"
  pure ⟨⟨s.funcs.toList, s.data.toList⟩⟩

end NistP.Edge.C
