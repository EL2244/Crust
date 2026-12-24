import NistP.Edge.Core
import NistP.Edge.Known
import NistP.Edge.Cpp
/-!
# Reading C

From the tokens of a translation unit to a `Program`, for LP64 little-endian targets and the choices of gcc and clang
where the standard leaves them to the compiler.  The reading writes out conversions, sizes and offsets, and folds
constants by the meaning of the operators.  It refuses what it does not know, and text whose result may depend on an
order of evaluation that C does not fix, on casts between object types, on padding, or on objects that change between calls.

Taken for granted: the text compiles; a pointer that a caller passes is aligned for its type, and objects of different
types other than bytes don't overlap (types of objects are not part of the meaning); memory that is reached through an integer has
no declared type; the stack is large enough; the names of functions are bound to these definitions.
-/
namespace NistP.Edge.C

inductive CT where
  | void
  | int (bits : Nat) (signed : Bool) (other : Bool := false)     -- other: plain char, long long
  | ptr (t : CT) | arr (t : CT) (n : Option Nat) | struct (id : Nat)
  | vec (lanes : Nat) (signed : Bool := false) (loose : Bool := false)   -- of 64-bit words; signed: the type of the intrinsics; loose: aligned(8), may_alias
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
/-- A pointer to vectors, at any depth. -/
def toVec : CT → Bool
  | .ptr (.vec _ true _) | .ptr (.const (.vec _ true _)) | .ptr (.vec _ _ true) | .ptr (.const (.vec _ _ true)) => false
  | .ptr t => (t.loose matches .vec ..) || (t.loose matches .arr (.vec ..) _) || t.toVec
  | .const t | .arr t _ | .func t _ => t.toVec
  | _ => false
def isPtr (t : CT) : Bool := t.bare matches .ptr _
end CT

def i32 : CT := .int 32 true
def u64 : CT := .int 64 false
def U64 : Ty := ⟨64, false, true⟩

def known : Std.HashSet String := .ofList library

structure Layout where
  fields : List (String × CT × Nat)
  size : Nat
  align : Nat
  parts : List (Nat × Nat)          -- the scalars: offset and size
  pointers : Bool
  union : Bool := false
  alias : Bool := false             -- may_alias
  deriving BEq, Inhabited

abbrev Layouts := Array (Option Layout)

def CT.size (l : Layouts) : CT → Option Nat
  | .int b .. => some (b / 8)
  | .ptr _ => some 8
  | .vec n .. => some (8 * n)
  | .arr t n => do pure ((← n) * (← t.size l))
  | .struct i => (l[i]?.join).map (·.size)
  | .const t => t.size l
  | _ => none
def CT.align (l : Layouts) : CT → Nat
  | .arr t _ | .const t => t.align l
  | .struct i => ((l[i]?.join).map (·.align)).getD 1
  | .vec _ false true => 8
  | t => (t.size l).getD 1
def CT.pointers (l : Layouts) : CT → Bool
  | .ptr _ => true
  | .arr t _ | .const t => t.pointers l
  | .struct i => (l[i]?.join).any (·.pointers)
  | _ => false
def CT.parts (l : Layouts) : CT → List (Nat × Nat)
  | .arr t n => let (p, s) := (t.parts l, (t.size l).getD 0)
    (List.range (n.getD 0)).flatMap fun i => p.map fun x => (s * i + x.1, x.2)
  | .vec n .. => (List.range n).map fun i => (8 * i, 8)
  | .struct i => ((l[i]?.join).map (·.parts)).getD []
  | .const t => t.parts l
  | t => [(0, (t.size l).getD 0)]

/-- Words and bytes only. -/
def CT.wordy (l : Layouts) : Nat → CT → Bool
  | 0, _ => false
  | n + 1, .arr t _ | n + 1, .const t => t.wordy l n
  | n + 1, .struct i => (l[i]?.join).any (·.fields.all (·.2.1.wordy l n))
  | _, t => t == u64 || t matches .int 8 ..

/-- A pointer, at any depth, to what is aligned to more than 8: such objects are read by words, so the alignment would not be asked. -/
def CT.toWide (l : Layouts) : CT → Bool
  | .ptr t => (match t.loose with | .int 128 .. | .arr (.int 128 ..) _ => true | .vec .. => false | u => u.align l > 8) || t.toWide l
  | .const t | .arr t _ => t.toWide l
  | .func a b | .cons a b => a.toWide l || b.toWide l
  | _ => false

inductive Entry where
  | var (x decl : Nat) (t : CT)     -- a vector takes the variables from x on
  | obj (x : Nat) (t : CT)          -- x points to it
  | glob (g : Nat) (t : CT)
  | func (t : CT)
  | type (t : CT)
  | num (n : Nat)
  deriving Inhabited

inductive Place where
  | val | var (x decl : Nat)
  | mem (whole : Bool)              -- the code is the address; whole: of an object, not of a part
  | later (f args : Code)           -- a call that wants the place of its result
  deriving Inhabited

structure E where
  ty : CT
  code : Code
  place : Place := .val
  test : Option Code := none        -- where only the truth counts
  drop : Option Code := none        -- where the value is not used
  bool : Bool := false              -- 0 or 1
  lanes : List Code := []
  member : Bool := false
  shared : Bool := false            -- in a union: compilers let members overlap only where the union is named
  passing : Bool := false           -- in an object without a name, to which no pointer is kept
  carried : Option CT := none       -- a pointer of this type that has come from a vector register as a word; only a cast takes it
  deriving Inhabited

structure Param where
  name : Option Tok
  ty : CT
  len : Option Nat                  -- bytes, as declared
  restrict : Bool
  deriving Inhabited

structure Declarator where
  name : Option Tok := none
  wrap : CT → CT := id
  params : Option (List Param) := none
  count : Option Code := none       -- of an array of variable length
  restrict : Bool := false
  deriving Inhabited

structure Spec where
  ty : CT
  storage : String
  align : Nat
  deriving Inhabited

structure S where
  pos : Nat := 0
  ahead : List Tok := []      -- the tokens from pos on, so that none is looked up by its place
  names : Std.HashMap String Entry := {}
  here : List String := []
  tags : Std.HashMap String Nat := {}
  layouts : Layouts := #[]
  data : Array (Nat × List Init) := #[]
  dataNames : Array String := #[]
  funcs : Array (String × Func × Bool × List String) := #[]       -- from a system header; names of the variables
  touches : Std.HashMap String (Bool × Bool) := {}                -- reads memory, writes memory
  slots : Array String := #[]
  decls : Nat := 0
  taken : List Nat := []            -- declarations whose address is taken
  found : List Nat := []
  ret : CT := .void
  inside : Bool := false
  strict : Bool := false            -- the function has restrict parameters
  finds : Bool := false             -- it loads a pointer, makes one from an integer, or calls through one
  finders : List String := []
  stricts : List String := []
  statics : List String := []
  foreign : List String := []       -- functions of earlier units that this one has not declared
  positive : List Nat := []         -- variables that begin as constants above 0
  counts : List Nat := []           -- variables that are lengths of arrays
  params : Nat := 0
  current : String := ""
  inAsm : Bool := false             -- an operand "+m" of assembly
  held : List (Nat × CT) := []      -- vectors in which movq keeps a word, and its type
  lanesUsed : List Nat := []        -- vectors that are read or written otherwise
  worded : List Nat := []           -- words in which movq has put a pointer, until a block gives them to a cast
  saver : Bool := false             -- the function clears a register that compilers may take for the base of the frame
  savers : List String := []
  apart : List String := []         -- functions that are not inlined
  varies : Bool := false            -- an expression names more than constants
  inlining : List String := []      -- the attributes on it that have been read since the declaration began
  unit : String := ""              -- the file, if there are several: it stands before the names of static functions
  hidden : List String := []        -- static objects
  overlaid : List (Nat × Nat × Bool) := []   -- a structure of words, one that may alias over it, and whether that holds more than words and bytes
  opened : List Nat := []           -- structures whose words are named or copied
  skews : Nat := 0
  enums : List String := []
  temps : List (Nat × Nat × Nat) := []      -- objects without a name: variable, size, alignment
  canBreak : Bool := false
  canGoOn : Bool := false

structure Input where
  toks : Array Tok
  switches : List String

abbrev P := ReaderT Input (StateT S (Except String))

def peek (k := 0) : P Tok := do pure ((← get).ahead.getD k { kind := .sign, text := "" })
def fail {α : Type} (msg : String) : P α := do
  let p := (← get).pos
  throw s!"{msg}, near: {spell ((← read).toks.extract (p - 8) (p + 8)).toList}"
/-- Repeats p while it gives true; refused at the bound. -/
def whileTrue (p : P Bool) : Nat → P Unit
  | 0 => fail "too many declarations"
  | k + 1 => do if ← p then whileTrue p k
/-- By insertion -/
def sorted (l : List String) : List String := l.foldr (fun a r => r.takeWhile (· ≤ a) ++ a :: r.dropWhile (· ≤ a)) []
def next : P Tok := do let t ← peek; modify fun s => { s with pos := s.pos + 1, ahead := s.ahead.tail }; pure t
def at' (s : String) (k := 0) : P Bool := do let t ← peek k; pure (t.text == s && (t.kind == .sign || t.kind == .id))
def accept (s : String) : P Bool := do if ← at' s then discard next; pure true else pure false
def expect (s : String) : P Unit := do unless ← accept s do fail s!"{s} expected"
def sure {α : Type} (o : Option α) (msg : String) : P α := match o with | some a => pure a | none => fail msg
def linked (x : String) : P String := do
  let s ← get
  pure (if s.statics.contains (s.unit ++ x) then s.unit ++ x else x)
def sizeOf' (t : CT) : P Nat := do sure (t.size (← get).layouts) "a type without a size"
/-- Goes back to the state `s` after an operand that is not evaluated.  clang runs the assembly of a block in some of them. -/
def unevaluated (s : S) : P Unit := do
  if ((← read).toks.extract s.pos (← get).pos).any (·.text == "{") then fail "a block that is not evaluated"
  modify fun u => { s with pos := u.pos, ahead := u.ahead }
/-- What is seen as bytes has no padding. -/
def dense (t : CT) (read := false) : P Unit := do
  let ls := (← get).layouts
  if let .struct i := t.bare then if (ls[i]?.join).any fun l => l.union && l.fields.any fun f => f.2.1.size ls != some l.size then fail "a union with padding"
  if read then return
  unless ((t.parts (← get).layouts).map (·.2)).sum == (← sizeOf' t) do fail "padding"
def fresh (name := "") (n := 1) : P Nat :=
  modifyGet fun s => (s.slots.size, { s with slots := s.slots ++ Array.replicate n name })

def declare (x : Tok) (e : Entry) : P Unit := do
  if x.kind != .id || keywords.contains x.text || (if (← get).inside then reserved x.text else reservedAtTop x.text && !x.text.startsWith "memory") && !x.sys then fail s!"the name {x.text}"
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
  | .cast _ _ a | .span a | .toInt a | .toPtr a | .ret a => effects k a
  | .load _ a | .probe _ a => (effects k a).add { loads := true }
  | .alloca a => (effects k a).add { stores := true, direct := true }
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b => (effects k a).add (effects k b)
  | .store _ a b => ((effects k a).add (effects k b)).add { stores := !nameless k a, direct := !nameless k a }
  | .ite a b c => (effects k a).add ((effects k b).add (effects k c))
  | .copy _ a b c | .fill a b c => ((effects k a).add ((effects k b).add (effects k c))).add { loads := true, stores := !nameless k a }
  | .apart a b c d => ((effects k a).add (effects k b)).add ((effects k c).add (effects k d))
  | .call f a =>
    let t := match f with | .fn "__edge_constant_p" => (false, false) | .fn f => k.getD f (true, true) | _ => (true, true)
    ((effects k f).add (effects k a)).add { loads := t.1, stores := t.2, calls := true }
  | _ => {}

def fx (c : Code) : P Fx := do pure (effects (← get).touches c)

/-- Whether the code may store outside the objects of its own scopes. -/
def storesOut (k : Std.HashMap String (Bool × Bool)) (own : List Nat) : Code → Bool
  | .store _ a b => !rooted own a || storesOut k own a || storesOut k own b
  | .copy _ d s n | .fill d s n => !rooted own d || storesOut k own d || storesOut k own s || storesOut k own n
  | .alloca a => storesOut k own a
  | .call f a => (match f with | .fn f => (k.getD f (true, true)).2 | _ => true) || storesOut k own a
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .ret a | .load _ a | .probe _ a => storesOut k own a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b => storesOut k own a || storesOut k own b
  | .ite a b c => storesOut k own a || storesOut k own b || storesOut k own c
  | .apart a b c d => storesOut k own a || storesOut k own b || storesOut k own c || storesOut k own d
  | _ => false
where
  rooted (own : List Nat) : Code → Bool
    | .get x => own.contains x
    | .step _ _ p _ | .narrow p _ => rooted own p
    | _ => false

def objects : Code → List Nat
  | .scope x a _ b => x :: objects a ++ objects b
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .ret a | .load _ a | .probe _ a | .alloca a => objects a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .store _ a b | .call a b => objects a ++ objects b
  | .ite a b c | .copy _ a b c | .fill a b c => objects a ++ objects b ++ objects c
  | .apart a b c d => objects a ++ objects b ++ objects c ++ objects d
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

def U128 : Ty := ⟨128, false, true⟩
def wide (c : Code) : Code := castTo U64 U128 c
def low (c : Code) : Code := castTo U128 U64 c
def high (c : Code) : Code := low (op .shr U128 c (.num 64))
def joined (lo hi : Code) : Code := op .or U128 (op .shl U128 (wide hi) (.num 64)) (wide lo)

/-- Four lanes of 32 bits without sign, two in a word; for variables only. -/
def quarters : CT := .vec 2 true true      -- no other type is read so: vectors that may alias have words without sign
def half (c : Code) (k : Nat) : Code := if k = 0 then op .and U64 c (.num (2 ^ 32 - 1)) else op .shr U64 c (.num 32)
def paired (lo hi : Code) : Code := op .or U64 (half lo 0) (op .shl U64 hi (.num 32))

def CT.quartered : CT → Bool
  | .vec 2 true true => true
  | .const t | .arr t _ | .ptr t => t.quartered
  | _ => false
def intTy (t : CT) : P Ty := sure t.ty? "an integer is expected"

/-- The value of an expression: arrays and functions become pointers, objects are read. -/
def value (e : E) : P E := do
  match e.ty.bare, e.place with
  | .func .., _ => pure { ty := .ptr e.ty, code := e.code }
  | .arr t _, .mem whole =>
    if e.shared then fail "a pointer into a union"
    if e.passing then fail "a pointer into an object without a name"
    pure { ty := .ptr t, code := ← if whole then pure e.code else do pure (.narrow e.code (.num (← sizeOf' e.ty))) }
  | .struct _, _ | _, .val => pure e
  | .vec n s _, .var x _ =>
    modify fun s => { s with lanesUsed := x :: s.lanesUsed }
    pure { ty := if e.ty.bare == quarters then quarters else .vec n s, code := .stop, lanes := (List.range n).map fun k => .get (x + k) }
  | .vec n s _, .mem _ => do still e.code; pure { ty := .vec n s, code := .stop, lanes := (List.range n).map fun k => .load 8 (shift e.code (8 * k)) }
  | t, .var x _ => pure { ty := t, code := .get x }
  | t@(.int 128 ..), .mem _ => do      -- as two words, like vectors
    still e.code; pure { ty := t, code := castTo U128 (← intTy t) (joined (.load 8 e.code) (.load 8 (shift e.code 8))) }
  | t, .mem _ =>
    if t.isPtr then modify ({ · with finds := true })
    if (← fx e.code).direct then fail "a store in the address of a read"
    pure { ty := t, code := .load (← sizeOf' t) e.code }
  | _, _ => fail "value"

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
    if let .struct i := a.bare then      -- a structure that may alias, over words
      if cast && (l[i]?.join).any (fun y => y.alias && !y.pointers && y.align ≤ 8) &&
          (b.bare == u64 && a.wordy l 16 || match b.bare with | .struct j => (l[j]?.join).any (·.fields.all (·.2.1.loose matches .arr (.int 64 false false) _)) | _ => false) then
        if let .struct j := b.bare then modify fun s => { s with overlaid := (j, i, !a.wordy l 16) :: s.overlaid }
        return e.code
    unless a.loose == b.loose || ((a.loose matches .vec _ true _) || (a.loose matches .vec _ _ true)) && (b.loose matches .int 64 false _) && cast || !(a matches .func ..) && !(b matches .func ..) && a.bytes && (cast || a.bare == .void || b.bare == .void) do
      fail "pointers to different types"
    if a.loose != b.loose && b.pointers (← get).layouts then fail "the bytes of a pointer"
    if a.loose != b.loose && (b.loose matches .struct _) && (b.size (← get).layouts).isNone then fail "bytes of an incomplete structure"
    if a.loose != b.loose && (b.size (← get).layouts).isSome then dense b
    pure e.code
  | .ptr a, .int 64 false _ =>
    if isNull e then return e.code
    -- in the operand of assembly that names six words anew, the round trip through an integer
    if let .toInt c := e.code then if (← get).inAsm && cast then return c
    -- only a pointer to bytes that is rounded up to a multiple of 8
    let .bin .and _ (.bin .add _ (.toInt _) (.num 7)) (.num 0xfffffffffffffff8) := e.code | fail "an integer as a pointer"
    unless cast && a == u64 do fail "an integer as a pointer"
    modify ({ · with finds := true })
    pure (.toPtr e.code)
  | .ptr a, .void =>      -- a pointer that went through a vector register as a word gets its own type again
    unless cast && e.carried == some (.ptr a) do fail "conversion"
    modify ({ · with finds := true }); pure e.code
  | .ptr _, .int .. => if isNull e then pure e.code else fail "an integer as a pointer"
  | .int 64 false _, .ptr a => if cast && (a == .int 8 false || (← get).inAsm) then pure (.toInt e.code) else fail "a pointer as an integer"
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

/-- Zeros in all members.  An initialiser leaves padding unspecified, so it stays unset. -/
def cleared (p : Code) (t : CT) : P (List Code) := do
  let runs := (t.parts (← get).layouts).foldl (init := []) fun
    | (o, n) :: r, (a, k) => if o + n = a then (o, n + k) :: r else if a + k ≤ o + n then (o, n) :: r else (a, k) :: (o, n) :: r
    | [], x => [x]
  pure (runs.reverse.map fun (o, n) => .fill (shift p o) (.num 0) (.num n))

/-- A new object without a name, which lasts as long as the call of the function. -/
def temporary (t : CT) : P Nat := do
  unless (← get).inside do fail "a structure without a name"
  dense t true
  let (x, n) := (← fresh, ← sizeOf' t)
  modify fun s => { s with temps := (x, n, t.align s.layouts) :: s.temps, touches := s.touches.insert s!"#{x}" (false, false) }
  pure x

/-- The structure that a call returns gets a place. -/
def placed (e : E) : P E := do
  let .later f a := e.place | pure e
  let x ← temporary e.ty
  pure { ty := e.ty, code := .seq (.call f (.arg (.get x) a)) (.get x), place := .mem false, passing := true }

def dropped (e : E) : P Code := do
  if let some c := e.drop then return c
  match e.place, e.ty.bare with
  | .mem _, .int .. | .mem _, .ptr _ => pure (.probe (← sizeOf' e.ty) e.code)
  | .later .., _ => (·.code) <$> placed e
  | _, .vec .. => fail "a dropped value"
  | _, _ => (·.code) <$> value e

def lanesOf (n : Nat) (e : E) : P (List Code) := do
  let e ← value e
  if let .vec m .. := e.ty.bare then if m == n then return e.lanes
  let c ← convert u64 e
  unless (e.code matches .num _) || (← intTy e.ty) == U64 do fail "a scalar beside a vector"
  still c
  pure (.replicate n c)

def operators : List (String × Nat × Op) :=
  [("|", 3, .or), ("^", 4, .xor), ("&", 5, .and), ("==", 6, .eq), ("!=", 6, .ne), ("<", 7, .lt), ("<=", 7, .le), (">", 7, .gt),
   (">=", 7, .ge), ("<<", 8, .shl), (">>", 8, .shr), ("+", 9, .add), ("-", 9, .sub), ("*", 10, .mul), ("/", 10, .div), ("%", 10, .mod)]

def arith (o : Op) (a b : E) : P E := do
  let (a, b) := (← value a, ← value b)
  unordered a.code b.code
  if a.ty == quarters then      -- sums, and comparisons, which give masks without a branch
    let y ← if b.ty == quarters then pure b.lanes else match b.code with
      | .num n => if n < 2 ^ 31 then pure (.replicate 2 (.num (n * (2 ^ 32 + 1)))) else fail "a scalar beside a vector"
      | _ => fail "a scalar beside a vector"
    let f (u v : Code) := if o == .add then op .add U64 u v else op .sub U64 (.num 0) (op .shr U64 (op .sub U64 (op .xor U64 u v) (.num 1)) (.num 63))
    unless o == .add || o == .eq do fail "an operator on vectors"
    still (seqs (a.lanes ++ y))
    return { ty := quarters, code := .stop, lanes := List.zipWith (fun u v => paired (f (half u 0) (half v 0)) (f (half u 1) (half v 1))) a.lanes y }
  match a.ty.bare, b.ty.bare with
  | .vec n s _, _ | _, .vec n s _ =>
    if b.ty == quarters then fail "an operator on vectors"
    unless [.or, .xor, .and, .shl, .add, .sub].contains o || o == .shr && !s do fail "an operator on vectors"
    unordered (seqs (← lanesOf n a)) (seqs (← lanesOf n b))
    pure { ty := .vec n s, code := .stop, lanes := List.zipWith (op o U64) (← lanesOf n a) (← lanesOf n b) }
  | .ptr t, _ =>
    if (o == .eq || o == .ne) && isNull b then
      return { ty := i32, code := if o == .eq then .ite a.code (.num 0) (.num 1) else .ite a.code (.num 1) (.num 0), bool := true }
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
  if t.bare == .void || (t.bare matches .vec _ true _) then fail "void or an intrinsic vector is read"
  pure { ty := t, code := p.code, place := if t matches .func .. then .val else .mem false }

/-- (The driver of a proof, which no compiler sees, lays words into such structures.) -/
def opens (i : Nat) : P Unit := modify fun s => if s.unit == "driver.c:" then s else { s with opened := i :: s.opened }
def inner (l : Layouts) : Nat → CT → List Nat
  | n + 1, .arr t _ | n + 1, .const t => inner l n t
  | n + 1, .struct i => i :: ((l[i]?.join).map (·.fields.flatMap (inner l n ·.2.1))).getD []
  | _, _ => []
def copies (t : CT) : P Unit := do
  for i in inner (← get).layouts 16 t do
    opens i
    if ((← get).layouts[i]?.join).any (·.alias) then dense (.struct i)

def member (s : E) (x : String) : P E := do
  let s ← placed s
  let (.struct i, .mem _) := (s.ty.bare, s.place) | fail "a structure is expected"
  dense s.ty true
  opens i
  let (t, off) ← sure (((← get).layouts[i]?.join).bind (·.fields.lookup x)) "no such member"
  pure { ty := if s.ty.isConst then t.fixed else t, code := shift s.code off, place := .mem false, member := true, passing := s.passing,
         shared := s.shared || ((← get).layouts[i]?.join).any (·.union) }

/-- Puts `r` into the variable or at the address, which needs no care for order. -/
def putValue (t : CT) (place : Place) (addr : Code) (r : E) : P Code := do
  if let .struct _ := t.bare then copies t
  match t.bare, place, r.place with
  | .vec n .., .var x _, _ =>
    modify fun s => { s with lanesUsed := x :: s.lanesUsed }
    let l ← lanesOf n r
    -- a lane that reads a lane before it is computed aside first
    unless ← l.zipIdx.anyM (fun (c, k) => do pure ((← fx c).reads.any fun y => x ≤ y && y < x + k)) do
      return seqs (l.zipIdx.map fun (c, k) => .set (x + k) c)
    let t ← fresh "" n
    pure (seqs (l.zipIdx.map (fun (c, k) => .set (t + k) c) ++ (List.range n).map fun k => .set (x + k) (.get (t + k))))
  | .vec n .., _, _ =>
    still addr
    let l ← lanesOf n r
    let put (l : List Code) := l.zipIdx.map fun (c, k) => Code.store 8 (shift addr (8 * k)) c
    if !(← fx (seqs l)).loads then return seqs (put l)
    let x ← fresh "" n
    pure (seqs (l.zipIdx.map (fun (c, k) => .set (x + k) c) ++ put ((List.range n).map fun k => .get (x + k))))
  | .struct _, .mem whole, .later f a =>
    unless whole && r.ty.bare == t.bare do fail "the place of a result"
    dense t true
    pure (.call f (.arg addr a))
  | .struct _, .mem _, .mem _ =>
    unless r.ty.bare == t.bare do fail "structures of different types"
    dense t true
    pure (.copy false addr r.code (.num (← sizeOf' t)))
  | .struct _, _, _ | .arr .., _, _ => fail "assignment"
  | _, .var x _, _ => .set x <$> convert t r
  | .int 128 .., .mem _, _ =>
    still addr
    let (v, x) := (← convert t r, ← fresh)
    let w := castTo (← intTy t) U128 (.get x)
    pure (seqs [.set x v, .store 8 addr (low w), .store 8 (shift addr 8) (high w), .get x])
  | _, .mem _, _ => do pure (.store (← sizeOf' t) addr (← convert t r))
  | _, _, _ => fail "assignment"

/-- `l = r`, or `l = l o r`; with `old` the value is that before. -/
def assignTo (l : E) (o : Option Op) (r : E) (old := false) : P E := do
  let r ← placed r
  if l.ty.isConst then fail "assignment"
  let all := seqs ((← value r).code :: (← value r).lanes)
  let y ← fx all
  let mut before := Code.unset
  let mut l := l
  match l.place with
  | .var x _ =>
    if y.writes.contains x then fail "a variable changes twice"
    if o.isNone && l.ty.isPtr && (← get).strict && x < (← get).params then fail "a pointer is replaced under restrict"
  | .mem _ =>
    unordered l.code all
    if y.direct || (← fx l.code).direct || o.isSome && y.stores then fail "an object may change twice"
    let w ← fx l.code
    if o.isSome && (w.stores || w.calls || !w.writes.isEmpty) && !(l.ty.bare matches .vec ..) then
      let t ← fresh
      before := .set t l.code
      l := { l with code := .get t }
  | _ => fail "assignment"
  let first (c : Code) := if before == .unset then c else .seq before c
  let new ← match o with | some o => arith o l r | none => pure r
  let code ← putValue l.ty l.place l.code new
  if (l.ty.bare matches .struct _) || (l.ty.bare matches .vec ..) then return { ty := .void, code }
  if !old then return { ty := l.ty.bare, code := first code }
  let t ← fresh
  pure { ty := l.ty.bare, code := first (.seq (.set t (← value l).code) (.seq code (.get t))), drop := first code }

def addData (name : String) (align : Nat) (d : List Init) : P Nat :=
  modifyGet fun s => (s.data.size, { s with data := s.data.push (align, d), dataNames := s.dataNames.push name })

/-- The bytes of a literal. -/
def unescape (s : String) : P (List Nat) := do
  let mut out := #[]
  let mut l := ((s.drop 1).dropEnd 1).toString.toList
  for _ in l do
    match l with
    | [] => break
    | '\\' :: c :: r =>
      let (d, base, rest) :=
        if c == 'x' then let (d, r) := r.span fun c => c.isDigit || "abcdefABCDEF".contains c; (d, "0x", r)
        else let d := ((c :: r).take 3).takeWhile fun c => '0' ≤ c && c ≤ '7'; (d, "0", (c :: r).drop d.length)
      if d.isEmpty then
        out := out.push (← sure ([('n', 10), ('t', 9), ('\\', 92), ('"', 34), ('\'', 39)].lookup c) "escape"); l := r
      else
        let (n, _) ← sure ((number (base ++ String.ofList d)).filter (·.1 < 256)) "escape"
        out := out.push n; l := rest
    | c :: r => out := out.push c.toNat; l := r
  pure out.toList

def strings : P (List Nat) := do
  let mut b := []
  for _ in [0:64] do
    if (← peek).kind != .str then break
    b := b ++ (← unescape (← next).text)
  pure b

def char : P CT := do pure (.int 8 (!(← read).switches.contains "__CHAR_UNSIGNED__") true)

def literal (s : String) : P E := do
  let (n, dec, suffix) ← sure (number s) "number"
  let (u, l) := (suffix.contains 'u', suffix.contains 'l')
  let kinds := [(32, true, !u && !l), (32, false, !l && (u || !dec)), (64, true, !u), (64, false, u || !dec)]
  let (b, sg, _) ← sure (kinds.find? fun (b, sg, ok) => ok && n < 2 ^ (b - sg.toNat)) "a number is too large"
  pure { ty := .int b sg (suffix.endsWith "ll"), code := .num n }

def constant (e : E) : P Nat := do
  let e ← promote e
  let .num n := e.code | fail "a constant is expected"
  if (← intTy e.ty).val n < 0 then fail "a negative constant" else pure n

/-! ## The intrinsics of x86 that SHAKE256 uses, on lanes of 64 bits

Immediates and masks are constants; a vector of indices for `permutex2var` is one of constants. -/

/-- The bitwise function of three inputs whose truth table is `imm` (bit a·4 + b·2 + c). -/
def ternary (imm : Nat) (a b c : Code) : Code :=
  let lit (x : Code) (one : Bool) := if one then x else op .xor U64 x (.num (2 ^ 64 - 1))
  let terms := (List.range 8).filter (imm.testBit ·) |>.map fun i => op .and U64 (op .and U64 (lit a (i.testBit 2)) (lit b (i.testBit 1))) (lit c (i.testBit 0))
  match terms with
  | [] => .num 0
  | t :: r => r.foldl (op .or U64) t

def rotl (x n : Code) : Code :=
  match n with
  | .num k => if k % 64 = 0 then x else op .or U64 (op .shl U64 x (.num (k % 64))) (op .shr U64 x (.num (64 - k % 64)))
  | n => let k := op .and U64 n (.num 63)
    op .or U64 (op .shl U64 x k) (op .shr U64 (op .shr U64 x (.num 1)) (op .sub U64 (.num 63) k))

/-- Word `w` (of 32 bits) of the lanes. -/
def dword (l : List Code) (w : Nat) : Code := op .and U64 (op .shr U64 (l.getD (w / 2) (.num 0)) (.num (32 * (w % 2)))) (.num (2 ^ 32 - 1))
def fromDwords (pick : Nat → List Code × Nat) (lanes : Nat) : List Code :=
  (List.range lanes).map fun j =>
    let (l, w) := pick (2 * j)
    let (m, v) := pick (2 * j + 1)
    if l == m && w % 2 = 0 && v = w + 1 then l.getD (w / 2) (.num 0) else op .or U64 (dword l w) (op .shl U64 (dword m v) (.num 32))

def intrinsic (f : String) (args : List E) : P (Option E) := do
  let n := if f.startsWith "_mm256_" then 4 else 2
  let vec (e : E) : P (List Code) := do
    let e ← value e
    let .vec m true _ := e.ty.bare | fail s!"{f}: a vector is expected"
    unless m == n do fail s!"{f}: a vector is expected"
    still (seqs e.lanes)
    pure e.lanes
  let imm (e : E) : P Nat := do
    let .num k ← convert u64 e | fail s!"{f}: a constant is expected"
    pure k
  let word (e : E) : P Code := do let c ← convert u64 e; still c; pure c
  let place (e : E) : P Code := do
    let e ← value e
    unless e.ty.bare matches .ptr (.vec _ true _) || e.ty.bare matches .ptr (.const (.vec _ true _)) do fail s!"{f}: a pointer to vectors is expected"
    still e.code; pure e.code
  let out (l : List Code) : P (Option E) := pure (some { ty := .vec n true, code := .stop, lanes := l })
  let masked (k : Nat) (l : List Code) := l.zipIdx.map fun (c, j) => if k.testBit j then c else .num 0
  let name := ((f.drop (if n = 4 then 7 else 4)).toString.replace "maskz_" "")
  let m := (f.splitOn "maskz_").length > 1
  let a := if m then args.drop 1 else args
  if m && !name.endsWith "_epi64" || n = 2 && ["permute4x64_epi64", "permutex_epi64"].contains name then fail s!"the intrinsic {f}"
  let k ← if m then imm args.head! else pure (2 ^ n - 1)
  let res ← match name, a with
    | "loadu_si256", [p] | "loadu_si128", [p] => do let p ← place p; pure ((List.range n).map fun j => .load 8 (shift p (8 * j)))
    | "setzero_si256", [] => pure (.replicate n (.num 0))
    | "set_epi64x", l => do
      unless l.length == n do fail f
      (l.reverse).mapM word
    | "set1_epi64x", [x] => do pure (.replicate n (← word x))
    | "ternarylogic_epi64", [x, y, z, i] => do
      let (x, y, z, i) := (← vec x, ← vec y, ← vec z, ← imm i)
      pure ((List.range n).map fun j => ternary i (x.getD j (.num 0)) (y.getD j (.num 0)) (z.getD j (.num 0)))
    | "permute4x64_epi64", [x, i] | "permutex_epi64", [x, i] => do
      let (x, i) := (← vec x, ← imm i)
      pure ((List.range n).map fun j => x.getD ((i >>> (2 * j)) % 4) (.num 0))
    | "shuffle_epi32", [x, i] => do
      let (x, i) := (← vec x, ← imm i)
      pure (fromDwords (fun d => (x, d / 4 * 4 + (i >>> (2 * (d % 4))) % 4)) n)
    | "blend_epi32", [x, y, i] => do
      let (x, y, i) := (← vec x, ← vec y, ← imm i)
      pure (fromDwords (fun d => (if i.testBit d then y else x, d)) n)
    | "rolv_epi64", [x, y] => do let (x, y) := (← vec x, ← vec y); pure (List.zipWith rotl x y)
    | "rol_epi64", [x, i] => do let (x, i) := (← vec x, ← imm i); pure (x.map (rotl · (.num i)))
    | "permutex2var_epi64", [x, y, z] => do
      let (x, y, z) := (← vec x, ← vec y, ← vec z)
      y.mapM fun | .num i => pure ((if (i / n) % 2 = 1 then z else x).getD (i % n) (.num 0)) | _ => fail s!"{f}: constant indices"
    | "xor_epi64", [x, y] => do let (x, y) := (← vec x, ← vec y); pure (List.zipWith (op .xor U64) x y)
    | "unpacklo_epi64", [x, y] => do let (x, y) := (← vec x, ← vec y); pure ((List.range n).map fun j => (if j % 2 = 0 then x else y).getD (j / 2 * 2) (.num 0))
    | "unpackhi_epi64", [x, y] => do let (x, y) := (← vec x, ← vec y); pure ((List.range n).map fun j => (if j % 2 = 0 then x else y).getD (j / 2 * 2 + 1) (.num 0))
    | "storeu_si256", [p, x] | "storeu_si128", [p, x] => do
      let (p, x) := (← place p, ← vec x)
      if (← fx (seqs x)).loads then fail s!"{f}: the value is read from memory"
      return some { ty := .void, code := seqs (x.zipIdx.map fun (c, j) => Code.store 8 (shift p (8 * j)) c) }
    | "zeroall", [] => return some { ty := .void, code := .unset }
    | _, _ => fail s!"the intrinsic {f}"
  out (masked k res)

/-- Functions of the system that are operations of the language. -/
def builtin (f : String) (a : List Code) : Option Code :=
  match f, a with
  | "memcpy", [d, s, n] | "__builtin_memcpy", [d, s, n] => some (.copy false d s n)
  | "memset", [d, v, n] | "__builtin_memset", [d, v, n] => some (.fill d v n)
  | "__builtin_alloca", [n] => some (.alloca n)
  | "__builtin_ctzll", [x] => some (.bin .ctz U64 x (.num 0))
  | "__builtin_clzll", [x] => some (.bin .clz U64 x (.num 0))
  | "__builtin_trap", [] => some .stop
  | "memmove", [d, s, n] => some (.copy true d s n)
  | "__builtin_prefetch", [p] => some (.probe 1 p)
  | _, _ => none

def callOf (f : E) (args : List E) : P E := do
  let f ← value f
  let .ptr (.func ret ps) := f.ty.bare | fail "a function is expected"
  unless args.length == ps.list.length do fail "the number of arguments"
  -- a vector goes as its lanes; one that is returned comes as one integer of all lanes
  let parts ← (ps.list.zip args).mapM fun (p, e) => do
    match p.bare with
    | .vec n .. => do
      let v ← value e
      unless v.ty.bare matches .vec .. do fail "a vector is expected"
      lanesOf n v
    | .struct _ => do      -- by its address; the function begins with a copy
      let e ← placed e
      unless (e.place matches .mem _) && e.ty.bare == p.bare && !e.shared do fail "a structure is expected"
      dense p true
      copies p
      pure [e.code]
    | _ => do pure [← convert p e]
  let whole := (ps.list.zip parts).map fun (p, l) => if p.bare matches .struct _ then .probe 1 (seqs l) else seqs l
  for (x, i) in (f.code :: whole).zipIdx do for y in whole.drop i do unordered x y
  let a := parts.flatten
  if ret.isPtr && (← get).strict then fail "a pointer is returned under restrict"
  unless f.code matches .fn _ do modify ({ · with finds := true })
  if f.code == .fn "fastp_w_ld" && (← read).switches.contains "__edge_generic" && !(a matches [_, .num _]) then fail "the index of ld is no number"
  if let .fn name := f.code then if let some c := builtin name a then return { ty := ret, code := c }
  let a := a.foldr .arg .nil
  if let .vec n s _ := ret then
    let t ← fresh
    let w : Ty := ⟨64 * n, false, true⟩
    let lane (k : Nat) := castTo w U64 (op .shr w (.get t) (.num (64 * k)))
    return { ty := .vec n s, code := .stop, lanes := (List.range n).map fun k => if k = 0 then .seq (.set t (.call f.code a)) (lane 0) else lane k }
  if ret matches .struct _ then pure { ty := ret, code := .call f.code a, place := .later f.code a }
  else pure { ty := ret, code := .call f.code a }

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
  init : CT → Nat → P (Nat × List (Nat × CT × E))     -- the number of elements; places with their values
  stmt : P Code
  block : P E

def typeWords : List String := ["void", "char", "short", "int", "long", "signed", "unsigned", "__int128"]

def startsType (k := 0) : P Bool := do
  let t ← peek k
  pure (t.kind == .id && (typeWords.contains t.text ||
    ["const", "volatile", "struct", "enum", "static", "extern", "typedef", "inline", "__attribute__", "__typeof__"].contains t.text ||
    (← get).names[t.text]? matches some (.type _)))

section
variable (R : Rec)

/-- Alignment and the size of a vector; other attributes that are accepted don't bear on the meaning. -/
def attributes : P (Nat × Nat) := do
  let mut r := (0, 0)
  for _ in [0:16] do
    unless ← accept "__attribute__" do break
    expect "("; expect "("
    for _ in [0:16] do
      let a := (← next).text
      if a == "aligned" || a == "vector_size" then
        expect "("; let n ← constant (← R.cond); expect ")"
        unless [8, 16, 32, 64].contains n do fail a
        r := if a == "aligned" then (max r.1 n, r.2) else (r.1, r.2 % 2 + n)
      else if ["visibility", "target", "zero_call_used_regs"].contains a then
        expect "("
        let s := String.ofList ((← strings).map Char.ofNat)
        expect ")"
        -- instructions may be taken away; they may be added where a switch names a target
        unless a != "target" || (s.splitOn ",").all (·.startsWith "no-") || (← read).switches.any fun s => s.startsWith "SHAKE256_TARGET=" || s.startsWith "SHAKE256_WIDTH=" || s == "__edge_target" do fail a
      else if a == "optimize" || a == "no_builtin" then
        expect "("; let x ← next; expect ","; let y ← next; expect ")"
        unless [x.text, y.text] == (if a == "optimize" then ["\"omit-frame-pointer\"", "\"no-tree-loop-distribute-patterns\""] else ["\"memset\"", "\"memcpy\""]) do fail a
      else if a == "section" then
        expect "("; let x ← next; expect ")"
        unless x.text == "\".text\"" do fail a
      else if a == "noinline" || a == "always_inline" then modify fun s => { s with inlining := a :: s.inlining }
      else if a == "may_alias" then r := (r.1, r.2 + 1)
      else unless ["unused", "warn_unused_result", "sysv_abi", "no_stack_protector", "used", "noclone", "minsize", "no_sanitize_address"].contains a do fail s!"the attribute {a}"
      unless ← accept "," do break
    expect ")"; expect ")"
  pure r

def plainAttributes : P Unit := do unless (← attributes R) == (0, 0) do fail "an attribute out of place"

def typeName : P CT := do
  let s ← R.spec
  let d ← R.declarator
  unless s.storage == "" && s.align == 0 && d.name.isNone && d.count.isNone && !d.restrict do fail "type name"
  pure (d.wrap s.ty)

def structure' (union := false) : P CT := do
  let (0, alias) ← attributes R | fail "an aligned structure"
  let tag ← if ← at' "{" then pure none else some <$> next
  if tag.any fun t => t.kind != .id || reserved t.text then fail "tag"
  let id ← match tag.bind ((← get).tags[·.text]?) with
    | some i => pure i
    | none => modifyGet fun s => (s.layouts.size, { s with
        layouts := s.layouts.push none, tags := tag.elim s.tags (s.tags.insert ·.text s.layouts.size) })
  unless ← accept "{" do
    if ((← get).layouts[id]?.join).isNone && !(← at' "*") then fail "an incomplete structure"
    return .struct id
  let old := (← get).layouts[id]?.join      -- from another file
  if (← get).inside || old.isSome && (← get).unit == "" then fail "a structure is defined here"
  let mut l : Layout := ⟨[], 0, 1, [], false, union, false⟩
  for _ in [0:256] do
    if ← accept "}" then
      if l.fields.isEmpty then fail "an empty structure"
      if ← at' "__attribute__" then fail "attribute of a structure"
      if union && l.pointers then fail "a union with pointers"
      let done := { l with alias := alias == 1, size := (l.size + l.align - 1) / l.align * l.align }
      if old.any (· != done) then fail "two structures of one name"
      if tag.isNone && (← get).unit != "" then if let some j := (← get).layouts.idxOf? (some done) then
        if (← get).enums.contains s!"#{j}" then fail "two structures without a tag of one shape"
        modify fun s => { s with enums := s!"#{j}" :: s.enums }
        return .struct j
      if (← get).enums.contains s!"#{id}" then fail "two structures of one shape"
      modify fun s => { s with enums := s!"#{id}" :: s.enums }
      modify fun s => { s with layouts := s.layouts.set! id (some done) }
      return .struct id
    let s ← R.spec
    for _ in [0:64] do
      let d ← R.declarator
      let (some x, t) := (d.name, d.wrap s.ty) | fail "member"
      unless s.storage == "" && d.count.isNone && !d.restrict && !reserved x.text && (l.fields.lookup x.text).isNone do fail "member"
      let (n, a) := (← sizeOf' t, max s.align (t.align (← get).layouts))
      let off := if union then 0 else (l.size + a - 1) / a * a
      if t.toVec || (CT.ptr t).toVec || t.toWide (← get).layouts || t.quartered then fail "member"
      if union then dense t
      let ls := (← get).layouts
      l := ⟨l.fields ++ [(x.text, t, off)], if union then max l.size n else off + n, max l.align a,
        if union && !l.fields.isEmpty then l.parts else l.parts ++ (t.parts ls).map (fun p => (off + p.1, p.2)),
        l.pointers || t.pointers (← get).layouts, union, false⟩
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
    if t.text == "__attribute__" then
      let (a, 0) ← attributes R | fail "vector_size"
      align := max align a
    else if typeWords.contains t.text then words := (← next).text :: words
    else if ["static", "extern", "typedef"].contains t.text then
      if storage != "" then fail "storage"
      storage := (← next).text
    else if ← accept "const" then fixed := true
    else if ← accept "inline" then unless storage == "static" do fail "inline without static before it"
    else if ["volatile", "__extension__"].contains t.text then discard next
    else if named.isSome || !words.isEmpty then break
    else if ← accept "__typeof__" then
      -- of a variable, of `&*(a)` for an array a, or of a function `*f`; not where restrict is near, which compilers keep in the type
      let s ← get
      expect "("
      let name (k : Nat) : P (Option Entry) := do let t ← peek k; pure (if t.kind == .id then s.names[t.text]? else none)
      let plain := (← at' ")" 1) && ((← name 0) matches some (.var ..) || (← name 0) matches some (.obj ..))
      let first := (← at' "&") && (← at' "*" 1) && (← at' "(" 2) && (← at' ")" 4) && (← at' ")" 5) &&
        match ← name 3 with | some (.obj _ (.arr ..)) | some (.glob _ (.arr ..)) => true | _ => false
      let called ← at' "*"
      let e ← R.unary
      expect ")"; still e.code
      unevaluated s
      unless s.inside && !s.strict && (plain && (e.ty.isPtr || e.ty.ty?.isSome) || first || called && (e.ty matches .func ..)) do fail "__typeof__"
      named := some e.ty
    else if ← accept "struct" then named := some (← structure' R)
    else if ← accept "union" then named := some (← structure' R true)
    else if ← accept "enum" then
      -- without negative values gcc and clang take unsigned int
      let tag ← if ← at' "{" then pure none else some <$> next
      if ← accept "{" then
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
        if let some x := tag then
          if (← get).inside || reserved x.text || (← get).tags.contains x.text || (← get).enums.contains x.text then fail "enum"
          modify fun s => { s with enums := x.text :: s.enums }
        named := some .void
      else
        unless tag.any ((← get).enums.contains ·.text) do fail "enum"
        named := some (.int 32 false)
    else if let some (.type u) := (← get).names[t.text]? then discard next; named := some u
    else break
  let sign := words.filter (["signed", "unsigned"].contains ·)
  let signed := sign != ["unsigned"]
  let t ← match named, sorted (words.filter (!["signed", "unsigned"].contains ·)), sign.length with
    | some t, [], 0 => pure t
    | none, ["void"], 0 => pure .void
    | none, ["char"], 0 => char
    | none, [], 0 | _, _, _ + 2 => fail "type"
    | none, ["char"], _ => pure (.int 8 signed)
    | none, ["short"], _ | none, ["int", "short"], _ => pure (.int 16 signed)
    | none, [], _ | none, ["int"], _ => pure (.int 32 signed)
    | none, ["long"], _ | none, ["int", "long"], _ => pure (.int 64 signed)
    | none, ["long", "long"], _ | none, ["int", "long", "long"], _ => pure (.int 64 signed true)
    | none, ["__int128"], _ => pure (.int 128 signed)
    | _, _, _ => fail "type"
  pure ⟨if fixed then t.fixed else t, storage, align⟩

def parameters : P (List Param) := do
  if (← at' "void") && (← at' ")" 1) then discard next; discard next; return []
  let mut ps := []
  let start := (← get).pos
  for _ in [0:32] do
    let s ← R.spec
    let d ← R.declarator
    unless s.storage == "" && s.align == 0 && d.count.isNone do fail "parameter"
    let p : Param ← match d.wrap s.ty with
      | t@(.arr u _) => pure ⟨d.name, .ptr u, t.size (← get).layouts, d.restrict⟩
      | t => pure ⟨d.name, t, none, d.restrict⟩
    unless (p.ty.isPtr || p.ty.ty?.isSome || (p.ty.bare matches .vec ..) || (p.ty.bare matches .struct _)) && !p.ty.toVec do fail "the type of a parameter"
    if let some x := p.name then modify fun s => { s with names := s.names.insert x.text (.var 0 0 p.ty) }
    if p.restrict then unless p.ty.bare matches .ptr (.int ..) || p.ty.bare matches .ptr (.const (.int ..)) do fail "restrict"
    ps := ps ++ [p]
    unless ← accept "," do break
  expect ")"
  if ((← read).toks.extract start (← get).pos).any (·.text == "{") then fail "parameter"
  pure ps

def declarator : P Declarator := do
  plainAttributes R
  let mut stars : CT → CT := id
  let mut restrict := false
  for _ in [0:32] do
    let f := stars
    if ← accept "*" then stars := fun t => .ptr (f t)
    else if ← accept "const" then stars := fun t => (f t).fixed
    else if ← accept "restrict" then restrict := true
    else break
  let mut d : Declarator := {}
  if (← at' "(") && ((← at' "*" 1) || (← at' "__attribute__" 1)) then
    expect "("; d ← R.declarator; expect ")"
    d := { d with params := none }
    if d.name.isSome && !((d.wrap .void).bare matches .ptr _) && !((d.wrap .void).loose matches .arr (.ptr _) _) then fail "declarator"
  else if (← peek).kind == .id && !(← at' "__attribute__") then d := { name := ← next }
  let simple := d.wrap .void == .void
  let mut suffix : CT → CT := id
  for k in [0:8] do
    let f := suffix
    if ← accept "[" then
      if ← accept "restrict" then restrict := true
      if ← accept "]" then
        if k > 0 then fail "array"
        suffix := fun t => f (.arr t none)
      else
        let before := (← get).varies
        modify ({ · with varies := false })
        let n ← promote (← R.assign)
        expect "]"
        let varies := (← get).varies
        modify ({ · with varies := before || varies })
        if n.code matches .num _ then
          if varies then fail "a length that is no constant for C"
          let n ← constant n
          if n = 0 then fail "array"
          suffix := fun t => f (.arr t n)
        else
          unless k = 0 && simple && !(← at' "[") && n.ty.bare == u64 do fail "array"
          d := { d with count := n.code }
          suffix := fun t => f (.arr t none)
    else if ← accept "(" then
      let ps ← within (parameters R)
      if k = 0 && simple then d := { d with params := ps }
      suffix := fun t => f (.func t.bare (ps.foldr (fun p r => .cons p.ty.bare r) .nil))
    else break
  let inner := d.wrap
  pure { d with wrap := fun t => inner (suffix (stars t)), restrict := restrict || d.restrict }

def primary : P E := do
  let t ← peek
  match t.kind with
  | .num => discard next; literal t.text
  | .chr =>
    let [c] ← unescape (← next).text | fail "character"
    if c < 128 then pure { ty := i32, code := .num c } else fail "character"
  | .str =>
    let b := (← strings) ++ [0]
    pure { ty := .arr (← char).fixed b.length, code := .glob (← addData "" 1 (b.map fun x => .val 1 (.int x))), place := .mem true }
  | .id =>
    discard next
    unless (← get).names[t.text]? matches some (.num _) do modify ({ · with varies := true })
    match (← get).names[t.text]? with
    | some (.var x d ty) => pure { ty, code := .stop, place := .var x d }
    | some (.obj x ty) => pure { ty, code := .get x, place := .mem true }
    | some (.glob g ty) => pure { ty, code := .glob g, place := .mem true }
    | some (.func ty) => do
      if (← get).foreign.contains t.text then fail s!"{t.text} is not declared"
      pure { ty, code := .fn (← linked t.text) }
    | some (.num n) => pure { ty := i32, code := .num n }
    | _ => fail s!"unknown name {t.text}"
  | .sign =>
    expect "("
    let e ← if ← at' "{" then R.block else R.expr
    expect ")"; pure e

def one : E := { ty := i32, code := .num 1 }

def postfix' : P E := do
  let t ← peek
  if t.kind == .id && t.text.startsWith "_mm" && (← at' "(" 1) then
    unless (← get).names.contains "__m256i" && ((← get).names["__m256i"]?.any fun | .type (.vec 4 true _) => true | _ => false) do fail "intrinsics without immintrin.h"
    discard next; expect "("
    let mut args := []
    for _ in [0:8] do
      if ← at' ")" then break
      args := args ++ [← R.assign]
      unless ← accept "," do break
    expect ")"
    for (x, i) in args.zipIdx do for y in args.drop (i + 1) do unordered (← value x).code (← value y).code
    let some e ← intrinsic t.text args | fail "intrinsic"
    return e
  let mut e ← primary R
  for _ in [0:64] do
    if ← accept "[" then
      let i ← R.expr
      expect "]"
      if let (.vec n s _, .mem w) := (e.ty.bare, e.place) then e := { e with ty := .arr (if e.ty.isConst then (CT.int 64 s).fixed else .int 64 s) n, place := .mem w }
      let a := { e with shared := false }
      unless (← value a).ty.isPtr do fail "index"
      e := { ← deref (← arith .add a i) with shared := e.shared }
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
  if ← accept "__extension__" then return ← R.unary
  if (← at' "-") && (← at' "(" 1) && (← at' "uintptr_t" 2) then      -- the words up to the next cache line: one of eight numbers, which the switches name
    let start := (← get).pos
    for w in ["-", "(", "uintptr_t", ")"] do expect w
    let p ← value (← R.unary)
    let text (a b : Nat) : P (List String) := do pure (((← read).toks.extract a b).toList.map (·.text))
    let x ← text (start + 4) (← get).pos
    for w in ["/", "8", "&", "7"] do unless (← next).text == w do fail "an address as a number"
    let params := (← get).params
    let room : Int := if (← read).switches.contains "room192" then 192 else 71424      -- the bytes of the whole object, so that X is its start
    -- only as (X + (-(uintptr_t)X / 8 & 7)), and once, since the switch names one number
    unless p.ty == .ptr u64 && (← at' ")") && (← at' ")" 1) && x.length + 3 ≤ start && (← text (start - x.length - 3) start) == "(" :: x ++ ["+", "("] &&
      (← get).skews == 0 && x.length == 3 && x.tail == ["->", "opaque"] && (match p.code with | .narrow (.get k) (.num n) => k < params && n == room | _ => false) do fail "an address as a number"      -- of what a parameter points to
    modify fun s => { s with skews := 1 }
    still p.code
    let sw := (← read).switches
    return { ty := u64, code := .num (← sure ((List.range 8).find? fun k => sw.contains s!"skew{k}") "no switch for the address") }
  if ← accept "__builtin_offsetof" then
    expect "("
    let .struct i := (← typeName R).bare | fail "offsetof"
    expect ","
    let x ← next
    let (_, off) ← sure (((← get).layouts[i]?.join).bind (·.fields.lookup x.text)) "offsetof"
    expect ")"
    return { ty := u64, code := .num off }
  if (← at' "(") && (← startsType 1) then
    expect "("; let t ← typeName R; expect ")"
    if (t matches .struct _) && (← at' "{") then
      let x ← temporary t
      let (_, given) ← R.init t 0
      for g in given do still (← value g.2.2).code
      if (← at' "." ) || (← at' "[") then fail "a literal with a suffix"
      let puts ← given.mapM fun (o, u, e) => putValue u (.mem false) (shift (.get x) o) e
      return { ty := t, code := seqs ((← cleared (.get x) t) ++ puts ++ [.get x]), place := .mem false, passing := true }
    let e ← R.unary
    if t == .void then return { ty := .void, code := ← dropped e }
    if (t matches .vec 2 false _) && e.ty == quarters then return { ← value e with ty := .vec 2 false }
    return { ty := t.bare, code := ← convert t e true }
  if ← accept "__builtin_constant_p" then
    -- the compiler's choice, which no theorem fixes: a function outside answers
    let s ← get
    expect "("; discard R.expr; expect ")"
    unevaluated s
    -- with the switch __edge_generic, 0: the arm that does not ask for a constant; but 1 in the helper ld, whose index is a number in every call
    if (← read).switches.contains "__edge_generic" then return { ty := i32, code := .num (s.current == "fastp_w_ld").toNat }
    return { ty := i32, code := .call (.fn "__edge_constant_p") (.arg (.num s.pos) .nil) }
  if ← accept "sizeof" then
    let s ← get
    let t ← if (← at' "(") && (← startsType 1) then do expect "("; let t ← typeName R; expect ")"; pure t else (·.ty) <$> R.unary
    unevaluated s
    return { ty := u64, code := .num (← sizeOf' t) }
  if ← accept "++" then return ← assignTo (← R.unary) (some .add) one
  if ← accept "--" then return ← assignTo (← R.unary) (some .sub) one
  if ← accept "*" then return ← deref (← R.unary)
  if ← accept "&" then
    let e ← R.unary
    if e.shared then fail "a pointer into a union"
    if e.passing then fail "a pointer into an object without a name"
    match e.place, e.code with
    | .var _ d, _ =>
      if e.ty.bare matches .vec .. then fail "address"
      modify fun s => { s with found := d :: s.found }
      return { ty := .ptr e.ty, code := .stop }
    | .mem _, c => return { ty := .ptr e.ty, code := ← if e.member then do pure (.narrow c (.num (← sizeOf' e.ty))) else pure c }
    | _, _ => fail "address"
  if ← accept "!" then
    let e ← value (← R.unary)
    if e.ty.isPtr then return { ty := i32, code := .ite e.code (.num 0) (.num 1), bool := true }
    return ← arith .eq e { ty := i32, code := .num 0 }
  if ← accept "+" then let e ← promote (← R.unary); return { ty := e.ty, code := e.code }
  if ← accept "-" then
    let e ← promote (← R.unary)
    return { ty := e.ty, code := op .sub (← intTy e.ty) (.num 0) e.code }
  if ← accept "~" then
    let e ← value (← R.unary)
    if e.ty matches .vec .. then return { e with lanes := e.lanes.map (op .xor U64 · (.num (2 ^ 64 - 1))) }
    let e ← promote e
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
  if a.ty == .void && b.ty == .void then return { ty := .void, code := choice c a.code b.code }
  if (a.ty.bare matches .struct _) && a.ty.bare == b.ty.bare then      -- the one that is chosen is read where it lies
    let (a, b) := (← placed a, ← placed b)
    unless (a.place matches .mem _) && (b.place matches .mem _) do fail "a choice of structures"
    return { ty := a.ty.bare, code := choice c a.code b.code, place := .mem false, passing := true, shared := a.shared || b.shared }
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

def initialiser (t : CT) (off : Nat) : P (Nat × List (Nat × CT × E)) := do
  let inner (parts : Nat → Option (CT × Nat)) : P (Nat × List (Nat × CT × E)) := do
    let mut r := #[]
    let mut skip := 0
    for j in [0:2 ^ 20] do
      if (t.bare matches .arr ..) && (← accept "[") then      -- a later place
        let k ← constant (← R.cond)
        expect "]"; expect "="
        if k < j + skip then fail "a place is named twice"
        skip := k - j
      let i := j + skip
      let (u, o) ← sure (parts i) "too many values"
      r := r ++ (← R.init u (off + o)).2
      let more ← accept ","
      if ← accept "}" then return (i + 1, r.toList)
      unless more do break
    fail "initialiser"
  match t.bare with
  | .arr u n =>
    if (← peek).kind == .str && u.bare matches .int 8 .. then
      let b := (← strings) ++ [0]
      let b := if n == some (b.length - 1) then b.dropLast else b
      if n.any (· < b.length) then fail "a string is too long"
      return (b.length, b.zipIdx.map fun (x, i) => (off + i, u, { ty := u.bare, code := .num x }))
    expect "{"
    let s ← sizeOf' u
    inner fun i => if n.all (i < ·) then some (u, s * i) else none
  | .vec n .. => if ← accept "{" then inner fun i => if i < n then some (u64, 8 * i) else none else
      let e ← R.assign
      if e.ty.bare matches .vec .. then pure (1, [(off, t, e)]) else fail "a vector is expected"
  | .struct i =>
    if ← accept "{" then
      let l := (((← get).layouts[i]?.join).map fun l => if l.union then l.fields.take 1 else l.fields).getD []
      inner fun k => l[k]?.map (·.2)
    else pure (1, [(off, t, ← R.assign)])
  | _ => pure (1, [(off, t, ← R.assign)])

/-- The address that a constant expression stands for. -/
def constPtr (data : Array (Nat × List Init)) : Code → Option Ptr
  | .glob g => (data[g]?.filter (!·.2.isEmpty)).map fun d => ⟨g, 0, (d.2.map (·.cells.length)).sum, 0⟩
  | .narrow p (.num n) => (constPtr data p).bind fun p => if p.off + n ≤ p.hi then some { p with lo := p.off, hi := p.off + n } else none
  | .step s t p (.num i) => (constPtr data p).bind fun p =>
    let o := p.off + s * t.val i
    if p.lo ≤ o ∧ o ≤ p.hi then some { p with off := o.toNat } else none
  | _ => none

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
          | c => .ptr <$> sure (constPtr (← get).data c) "a constant is expected"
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

/-- Compilers know functions of the C library by their names, static or not (`Known.lean`). -/
def declareFunc (x : Tok) (t : CT) (storage : String) : P Unit := do
  if (← get).inside then fail "a function is declared in a function"
  if let .func r _ := t then if r.quartered then fail "quarters returned"
  -- (no cast makes such a pointer, so among static functions it points to an object of its type)
  if storage != "static" && t.toWide (← get).layouts then fail "a pointer to double words is passed"
  unless x.sys || storage == "static" || x.text.startsWith "fastp" || ["384", "521"].any (fun c => (x.text.splitOn c).length > 1) || "fg".contains x.text.front && (x.text.drop 1).all Char.isDigit do
    fail s!"the name {x.text}"
  if !x.sys && known.contains x.text && (← get).unit != "driver.c:" then fail s!"{x.text} is the name of a library function"
  modify fun s => { s with foreign := s.foreign.erase x.text }
  if storage == "static" then modify fun s => { s with statics := (s.unit ++ x.text) :: s.statics }
  if let some old := (← get).names[x.text]? then
    let .func u := old | fail s!"{x.text} is declared twice"
    unless u == t do fail s!"{x.text} has two types"
  declare x (.func t)

/-- One declarator of a declaration that defines no function. -/
def declaration (s : Spec) (d : Declarator) : P (List Item) := do
  let x ← sure d.name "a name is expected"
  let (al, vec) ← attributes R
  let t := d.wrap s.ty
  let inside := (← get).inside
  if d.restrict then fail "restrict"
  if t.quartered && (t != quarters || s.storage != "") then fail "quarters"
  if t.toVec then fail "a pointer to vectors"
  if !inside && s.storage == "extern" && t.isConst && x.text.startsWith "fastp" then      -- its place is kept until it is defined
    match (← get).names[x.text]? with
    | none => declare x (.glob (← addData x.text 1 []) t)
    | some (.glob _ u) =>
      unless !(← get).hidden.contains ((← get).unit ++ x.text) && al == 0 && s.align == 0 && (u == t || match u, t with | .arr a _, .arr b none => a == b | _, _ => false) do fail s!"{x.text} has two types"
    | _ => fail s!"{x.text} is declared twice"
    return []
  if !inside && !(t matches .func ..) && (← get).names.contains x.text && !(s.storage == "" && ((← get).names[x.text]? matches some (.glob ..))) then fail s!"{x.text} is declared twice"
  if s.storage == "typedef" then
    if t == .int 32 false && vec == 16 && al == 0 && s.align == 0 && !inside then declare x (.type quarters); return []
    let (size, alias) := (vec / 2 * 2, vec % 2 == 1)
    -- a vector of 64-bit words, as such or aligned to 8 and may_alias
    -- (on other targets than x86-64, only aligned to 8: their layouts of wide vectors differ)
    unless s.align = 0 && d.count.isNone && (vec = 0 && al = 0 && !inside || (t matches .int 64 ..) && size ≥ 16 &&
        (al = 0 && !alias && (← read).switches.contains "__x86_64__" || al = 8 && alias && t == u64)) do fail "typedef"
    declare x (.type (if vec = 0 then t else .vec (size / 8) (t matches .int _ true _) alias))
    return []
  if vec ≠ 0 then fail "vector_size"
  if t matches .func .. then
    declareFunc x t s.storage; return []
  let align := max (max al s.align) (t.align (← get).layouts)
  if [al, s.align].any fun a => a ≠ 0 && a < align then fail "aligned"
  let complete (n : Nat) := match t with | .arr u none => .arr u n | t => t
  if s.storage == "static" || !inside && s.storage == "" && x.text.startsWith "fastp" then
    unless t.isConst && d.count.isNone do fail "a static object that may change"
    let kept := match (← get).names[x.text]? with | some (.glob g u) => if !inside && s.storage == "" then some (g, u) else none | _ => none
    if kept.isSome then modify fun s => { s with names := s.names.erase x.text, here := s.here.erase x.text }
    declare x (.type .nil)
    let (n, given) ← if ← accept "=" then R.init t 0 else pure (0, [])
    let d ← constData (complete n) given
    let g ← match kept with
      | some (g, u) => do
        unless u == t && (← get).data[g]!.2.isEmpty do fail "two definitions"
        modify fun s => { s with data := s.data.set! g (align, d) }; pure g
      | none => addData x.text align d
    if s.storage == "static" && !inside then modify fun z => { z with hidden := (z.unit ++ x.text) :: z.hidden }
    modify fun s => { s with names := s.names.insert x.text (.glob g (complete n)) }
    return []
  unless inside && s.storage == "" do fail "an object outside a function that may change"
  let decl ← modifyGet fun s => (s.decls, { s with decls := s.decls + 1 })
  let lanes := match t.bare with | .vec n .. => n | _ => 1
  let slot ← fresh x.text lanes
  if !(t.bare matches .arr ..) && !(t.bare matches .struct _) && !(← get).taken.contains decl then
    discard (sizeOf' t)
    declare x (.var slot decl t)
    let clear := (List.range lanes).map fun k => Item.code (.set (slot + k) .unset)
    unless ← accept "=" do return clear
    if let .vec n .. := t.bare then
      if ← at' "{" then
        modify fun s => { s with lanesUsed := slot :: s.lanesUsed }
        if t == quarters then
          let (4, given) ← R.init (.arr (.int 32 false) (some 4)) 0 | fail "initialiser"
          let l ← given.mapM fun (_, u, e) => do let c ← convert u e; still c; pure (castTo ⟨32, false, true⟩ U64 c)
          return [.code (.seq (.set slot (paired l[0]! l[1]!)) (.set (slot + 1) (paired l[2]! l[3]!)))]
        let (_, given) ← R.init t 0
        let lanes ← (List.range n).mapM fun k => do
          match given.find? (·.1 == 8 * k) with
          | some (_, u, e) => do let c ← convert u e; still c; pure c
          | none => pure (.num 0)
        return [.code (seqs (lanes.zipIdx.map fun (c, k) => .set (slot + k) c))]
    let e ← R.assign
    let c ← putValue t (.var slot decl) .stop e
    if let .set _ (.num (_ + 1)) := c then modify fun s => { s with positive := slot :: s.positive }
    let own := (← fx c).reads.any fun y => slot ≤ y && y < slot + lanes
    return (if own then clear else []) ++ [.code c]
  if t.loose == quarters || (t.bare matches .arr (.vec 2 true true) _) then fail "lanes of 32 bits in memory"
  declare x (.obj slot t)
  if (t.size (← get).layouts).isSome then dense t true
  if let some n := d.count then
    let .arr u _ := t | fail "array"
    let .get y := n | fail "array"
    unless (← get).positive.contains y do fail "an array whose length may be 0"
    modify fun s => { s with counts := y :: s.counts }
    return [.object slot (op .mul ⟨64, false, false⟩ n (.num (← sizeOf' u))) align]
  unless ← accept "=" do return [.object slot (.num (← sizeOf' t)) align]
  let (n, given) ← R.init t 0
  let t := complete n
  modify fun s => { s with names := s.names.insert x.text (.obj slot t) }
  let size ← sizeOf' t
  dense t true
  let covered := (← given.mapM fun g => sizeOf' g.2.1).sum
  let whole := match given with | [(_, u, _)] => u == t | _ => false
  let zeros := !whole && covered < size
  let given := given.filter fun g => !(zeros && g.2.2.code == .num 0)
  if !whole then for g in given do still (← value g.2.2).code
  let puts ← given.mapM fun (o, u, e) => do putValue u (.mem whole) (shift (.get slot) o) (← if whole then pure e else placed e)
  if ((← fx (seqs (← given.flatMapM fun g => do let v ← value g.2.2; pure (v.code :: v.lanes)))).reads.contains slot) then
    fail "an object in its own initialiser"
  let clear ← if zeros then cleared (.get slot) t else pure []
  pure ([.object slot (.num size) align] ++ (clear ++ puts).map .code)

def declarations : P (List Item) := do
  let s ← R.spec
  if s.ty == .void && (← accept ";") then return []
  let mut r := []
  for _ in [0:256] do
    r := r ++ (← declaration R s (← R.declarator))
    unless ← accept "," do break
  expect ";"
  pure r

def isDeclaration : P Bool := do pure ((← startsType) || (← at' "__extension__") && (← startsType 1))

def items : P Code := within do
  let mut r := #[]
  for _ in [0:2 ^ 20] do
    if ← accept "}" then return assemble r.toList
    if ← isDeclaration then r := r ++ (← declarations R) else r := r.push (.code (← R.stmt))
  fail "block"

/-- A block as an expression: variables, assembly, and the name of the variable that has the value. -/
def blockValue : P E := within do
  unless (← get).inside do fail "block"
  expect "{"
  modify ({ · with varies := true })
  let outer := (← get).slots.size
  let mut r : Array Code := #[]
  for _ in [0:16] do
    if ← isDeclaration then
      for i in ← declarations R do
        let .code c := i | fail "an object in an expression"
        r := r.push c
    else if ← at' "__asm__" then r := r.push (← R.stmt)
    else
      let e ← primary R
      let .var x _ := e.place | fail "block"
      expect ";"; expect "}"
      unless e.ty.isPtr || e.ty.ty?.isSome do fail "block"
      let code := seqs (r.push (.get x)).toList
      unless (← get).worded.contains x do return { ty := e.ty.bare, code }
      let some (.set y (.get l)) := r.back? | fail "block"
      let (all, before) := (← fx code, ← fx (seqs r.toList))
      unless y = x && outer ≤ x && !before.reads.contains x && all.writes.count x = 2 do fail "a pointer is kept in a word"
      modify fun s => { s with worded := s.worded.filter (· != x) }
      return { ty := .void, code, carried := (← get).held.lookup l }
  fail "block"

/-! ## A table of instructions in assembly

Each row: the template, the constraints of the outputs and the inputs, what is clobbered beside "memory", and the new values of the
outputs from the values of the operands (a value of an output that is only written is `unset`; the constraint "0" is the first
operand's value).  Operands are integers of 64 bits, but for flags and the places %w (32 bits), constants, and the base of a load,
whose operands have to spell the address of the object that is named. -/

def mul128 (a b : Code) : Code := op .mul U128 (wide a) (wide b)
def smul128 (a b : Code) : Code :=
  let s (x : Code) := castTo ⟨64, true, true⟩ U128 (castTo U64 ⟨64, true, true⟩ x)
  op .mul U128 (s a) (s b)
/-- The halves of a sum or difference of double words, as add and adc or sub and sbb give them. -/
def halves (o : Op) (a b : Code) : List Code := [low (op o U128 a b), high (op o U128 a b)]
def carryOut (a b c : Code) : Code := high (op .add U128 (op .add U128 (wide a) (wide b)) (wide c))
def borrowOut (a b c : Code) : Code := op .and U64 (high (op .sub U128 (op .sub U128 (wide a) (wide b)) (wide c))) (.num 1)
def nonzero32 (c : Code) : Code := op .ne U64 (op .and U64 c (.num 0xffffffff)) (.num 0)

def asmTable : List (String × List String × List String × (List Code → List Code)) :=
  let op' (l : List Code) (i : Nat) := l.getD i .unset
  [("mul %4\n\tadd {%2, %0|%0, %2}\n\tadc {%3, %1|%1, %3}", ["+r", "+r", "+a", "=&d", "r"], ["cc"], fun v =>
      let p := mul128 (op' v 2) (op' v 4)
      halves .add (joined (op' v 0) (op' v 1)) p ++ [low p, high p]),
   ("mulx {%5, %2, %3|%3, %2, %5}\n\tadd {%2, %0|%0, %2}\n\tadc {%3, %1|%1, %3}", ["+r", "+r", "=&r", "=&r", "d", "rm"], ["cc"], fun v =>
      let p := mul128 (op' v 4) (op' v 5)
      halves .add (joined (op' v 0) (op' v 1)) p ++ [low p, high p]),
   ("mulx {%3, %0, %1|%1, %0, %3}", ["=r", "=&r", "d", "rm"], [], fun v => let p := mul128 (op' v 2) (op' v 3); [low p, high p]),
   ("mul{q|} %3", ["=a", "=d", "0", "rm"], ["cc"], fun v => let p := mul128 (op' v 2) (op' v 3); [low p, high p]),
   ("imul{q|} %3", ["=a", "=d", "0", "rm"], ["cc"], fun v => let p := smul128 (op' v 2) (op' v 3); [low p, high p]),
   ("shld{q|} {%2, %1, %0|%0, %1, %2}", ["+r", "r", "J"], ["cc"], fun v =>
      let c := op .and U64 (op' v 2) (.num 63)
      [.ite (op .eq U64 c (.num 0)) (op' v 0) (op .or U64 (op .shl U64 (op' v 0) c) (op .shr U64 (op' v 1) (op .sub U64 (.num 64) c)))]),
   ("shrd{q|} {%2, %1, %0|%0, %1, %2}\n\tsar{q|} {%2, %1|%1, %2}", ["+r", "+r", "J"], ["cc"], fun v =>
      let c := op .and U64 (op' v 2) (.num 63)
      let I128 : Ty := ⟨128, true, false⟩
      let s := castTo I128 U128 (op .shr I128 (castTo U128 I128 (joined (op' v 0) (op' v 1))) c)
      [low s, high s]),
   ("mov{q %c2(,%1,1), %0| %0, [%1 * 1 + %c2]}", ["=r", "l", "i", "m"], [], fun v => [op' v 3]),
   ("mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}", ["=r", "r", "l", "m"], [], fun v => [op' v 3]),
   ("add {%2, %0|%0, %2}\n\tadc {%3, %1|%1, %3}", ["+&r", "+r", "rme", "rme"], ["cc"], fun v => halves .add (joined (op' v 0) (op' v 1)) (joined (op' v 2) (op' v 3))),
   ("sub {%2, %0|%0, %2}\n\tsbb {%3, %1|%1, %3}", ["+&r", "+r", "rme", "rme"], ["cc"], fun v => halves .sub (joined (op' v 0) (op' v 1)) (joined (op' v 2) (op' v 3))),
   ("adds %0, %x2, %x3", ["=r", "=@cccs", "r", "r"], [], fun v => [op .add U64 (op' v 2) (op' v 3), carryOut (op' v 2) (op' v 3) (.num 0)]),
   ("cmp %w4, 1\n\tadcs %0, %x2, %x3", ["=r", "=@cccs", "rZ", "rZ", "r"], [], fun v =>
      let c := nonzero32 (op' v 4)
      [op .add U64 (op .add U64 (op' v 2) (op' v 3)) c, carryOut (op' v 2) (op' v 3) c]),
   ("subs %0, %x2, %x3", ["=r", "=@cccc", "r", "r"], [], fun v => [op .sub U64 (op' v 2) (op' v 3), borrowOut (op' v 2) (op' v 3) (.num 0)]),
   ("cmp wzr, %w4\n\tsbcs %0, %x2, %x3", ["=r", "=@cccc", "rZ", "rZ", "r"], [], fun v =>
      let c := nonzero32 (op' v 4)
      [op .sub U64 (op .sub U64 (op' v 2) (op' v 3)) c, borrowOut (op' v 2) (op' v 3) c])]

/-- An object of the function and an offset in it, if the address is of this form. -/
def spot (own : List Nat) : Code → Option (Nat × Int)
  | .get x => if own.contains x then some (x, 0) else none
  | .narrow p _ => spot own p
  | .step n t p (.num k) => (spot own p).map fun (x, o) => (x, o + n * t.val k)
  | _ => none

/-- Outputs are variables, or words at fixed places of the function's own objects, and no two are one. -/
def outputs (outs : List E) : P Unit := do
  let own := (← get).names.toList.filterMap fun | (_, .obj x _) => some x | _ => none
  let places ← outs.mapM fun e => match e.place with
    | .var x _ => pure (x, (0 : Int))
    | .mem _ => sure (spot own e.code) "asm: an output outside the function's own objects"
    | _ => fail "asm: an output"
  for ((x, o), i) in places.zipIdx do
    if (places.drop (i + 1)).any fun (y, p) => x == y && (o - p).natAbs < 8 then fail "asm: two outputs in one place"

/-- The loads through an index register: the address that the base `p` and the index or offset `i` give is that of `m`. -/
def spells (scaled : Bool) (p i m : E) : P Unit := do
  let (p, i) := (← value p, ← value i)
  let index : Option Code := if scaled then some i.code else match i.code with
    | .num n => if n % 8 = 0 ∧ n < 2 ^ 31 then some (.num (n / 8)) else none
    | .bin .mul t (.num 8) j => if t == U64 then some j else none
    | _ => none
  let (.ptr t, some j, .mem _) := (p.ty.bare, index, m.place) | fail "asm: the address of a load"
  unless (t.bare matches .int 64 ..) && !(← fx m.code).calls && (← arith .add p { i with code := j }).code == m.code do fail "asm: the address of a load"

/-- The moves with which C keeps words in vector registers: `movq` copies a word or a pointer into the low lane and clears the high one, or copies
it back into a variable of its type (a pointer also into a word, which a block gives to a cast to that type); `lea` gives the address of an object that has a name; `xor` gives 0. -/
def parking (text : String) (c : String) (out : E) (ins : List (String × Option E)) (clobbers : List String) : P (Option Code) := do
  let word (t : CT) := t.isPtr || t.ty?.any (·.bits == 64)
  let .var x _ := out.place | pure none
  if out.ty.isConst || !(← read).switches.contains "__x86_64__" then return none
  match text, c, ins, clobbers with
  | "movq {%1, %0|%0, %1}", "=x", [(k, some e)], [] =>
    unless (k == "r" || k == "m" && word e.ty && ((e.place matches .var ..) || (e.place matches .mem _))) && out.ty == .vec 2 false false do fail "asm: movq"
    let v ← value e
    still v.code
    unless word v.ty && ((← get).held.lookup x).all (· == v.ty.bare) do fail "asm: movq"
    modify fun s => { s with held := (x, v.ty.bare) :: s.held }
    pure (some (.seq (.set x v.code) (.set (x + 1) (.num 0))))
  | "movq {%1, %0|%0, %1}", "=r", [("x", some { place := .var y _, ty := .vec 2 false false, .. })], [] =>
    let some t := (← get).held.lookup y | fail "asm: movq"
    unless out.ty == t || out.ty == u64 && t.isPtr do fail "asm: movq"
    if out.ty.isPtr then modify ({ · with finds := true }) else if t.isPtr then modify fun s => { s with worded := x :: s.worded }
    pure (some (.set x (.get y)))
  | "lea {%1, %0|%0, %1}", "=r", [("m", some e@{ place := .mem _, .. })], [] =>
    let own := (← get).names.toList.any fun | (_, .obj z _) => e.code == .get z | _ => false
    unless (own || (e.code matches .glob _)) && !e.shared && !e.member && out.ty == .ptr e.ty do fail "asm: lea"
    if (← get).strict && x < (← get).params then fail "a pointer is replaced under restrict"
    pure (some (.set x e.code))
  | "xor %k0, %k0", "=r", [], ["cc"] => if out.ty.ty?.any (·.bits == 64) then pure (some (.set x (.num 0))) else fail "asm: xor"
  | _, _, _, _ => pure none

/-- An instruction that clears a register which is named as clobbered, and so holds no variable. -/
def clearing (switches : List String) (text : String) (clobbers : List String) : Bool :=
  let rows := if switches.contains "__x86_64__" then
      [("edx", "rdx"), ("rbx", "rbx"), ("r12", "r12"), ("r13", "r13"), ("r14", "r14"), ("r15", "r15")].map fun (r, c) => (s!"xor \{%%|}{r}, \{%%|}{r}", [c, "cc"])
    else if switches.contains "__aarch64__" then
      (List.range 10).map (fun n => (s!"mov x{n + 19}, xzr", [s!"x{n + 19}"])) ++ (List.range 8).map fun n => (s!"movi v{n + 8}.16b, #0", [s!"v{n + 8}"])
    else []
  (rows.lookup text).any (·.all clobbers.contains) && clobbers.all fun c => rows.any (·.2.contains c)

/-- Assembly without instructions, fences, `xgetbv`, instructions that clear registers which hold no variable, the moves above, and the table. -/
def assembly (volatile : Bool) : P Code := do
  expect "("
  let text := String.ofList ((← strings).map Char.ofNat)
  let mut parts : Array (List (String × Option E)) := #[]
  for _ in [0:3] do
    unless ← accept ":" do break
    let mut l := []
    for _ in [0:16] do
      if (← peek).kind != .str then break
      let c := String.ofList ((← strings).map Char.ofNat)
      let e ← if parts.size < 2 then do
          expect "("
          modify ({ · with inAsm := c == "+m" })
          let e ← R.expr
          modify ({ · with inAsm := false })
          expect ")"; pure (some e)
        else pure none
      l := l ++ [(c, e)]
      unless ← accept "," do break
    parts := parts.push l
  expect ")"; expect ";"
  let clears (i r : String) (n : Nat) := s!"{i} \{%%|}{r}{n}, \{%%|}{r}{n}, \{%%|}{r}{n}"
  if let [[], [], l] := parts.toList then if clearing (← read).switches text (l.map (·.1)) then
    if l.any (["rbx", "x19"].contains ·.1) then modify ({ · with saver := true })
    return .unset
  if let [(c, some e)] :: ins :: more := parts.toList then
    if let some r ← parking text c e ins (more.flatten.map (·.1)) then return r
  -- a fence changes no value
  let fence := text == "lfence" && (← read).switches.contains "__x86_64__" && parts.size == 3 && parts[1]!.isEmpty && parts[0]!.all (·.1 == "+r")
  let arm := (← read).switches.contains "__aarch64__" && volatile
  match if fence then "" else text, parts.toList with
  | "", [] => pure .unset
  -- barriers, and PSTATE.DIT, which the functions outside read and write
  | ".inst 0xd50330ff", [[], [], [("memory", _)]] | "dsb nsh\n\tisb", [[], [], [("memory", _)]] => if arm then pure .unset else fail "asm"
  | "mrs %0, s3_3_c4_c2_5\n\t.inst 0xd503415f", [[("=r", some a@{ place := .var .., .. })], [], [("memory", _)]] =>
    unless arm && a.ty == u64 do fail "asm"
    putValue a.ty a.place a.code { ty := u64, code := .call (.fn "__edge_dit_on") .nil }
  | "msr s3_3_c4_c2_5, %0", [[], [("r", some a)], [("memory", _)]] =>
    unless arm && a.ty == u64 do fail "asm"
    pure (.call (.fn "__edge_dit_set") (.arg (← value a).code .nil))
  | "", outs :: more =>
    unless (more.drop 1).flatten.all (·.1 == "memory") do fail "asm"
    outputs ((outs.filter (·.1 != "+m")).filterMap (·.2))      -- (compilers store them again)
    let used ← (outs.map (·, "+r") ++ (more.headD []).map (·, "r")).mapM fun ((c, e), want) => do
      let some e := e | fail "asm"
      if c == "+m" && want == "+r" && (e.place matches .mem _) then
        -- the object is read anew; the meaning keeps it
        still e.code
        let n ← sizeOf' e.ty
        unless n % 8 = 0 do fail "asm"
        return seqs ((List.range (n / 8)).map fun k => .probe 8 (shift e.code (8 * k)))
      if c == "S" && want == "r" && (e.ty matches .func ..) && (e.code matches .fn _) && (← read).switches.contains "__aarch64__" then return .unset      -- a function's name: no code
      if (c == "+x" || c == "+w" && (← read).switches.contains "__aarch64__") && want == "+r" && (e.ty.bare matches .vec ..) && (e.place matches .var ..) then return (← value e).lanes.foldr .seq .unset
      unless c == want && (want == "r" || (e.place matches .var ..) || (e.place matches .mem _) && !(e.ty.bare matches .struct _)) do fail "asm"
      let v ← value e
      still v.code
      if (v.ty.bare matches .struct _) || (v.ty.bare matches .vec ..) then fail "asm"
      pure v.code
    pure (seqs used)
  | ".rept 64\n\tmovq %1, %0\n\t.endr", [[("=m", some a)], [("r", some z@{ code := .num 0, .. })], [("memory", _)]] =>      -- stores of zero
    unless volatile && a.ty == u64 && z.ty == u64 && (← read).switches.contains "__x86_64__" do fail "asm"
    putValue a.ty a.place a.code { ty := u64, code := .num 0 }
  | "xgetbv", [[("=a", some a), ("=d", some d)], [("c", some (c@{ code := .num _, .. }))]] =>
    let half (k : Nat) : E := { ty := .int 32 false, code := .call (.fn "xgetbv") (.arg c.code (.arg (.num k) .nil)) }
    let plain (e : E) := match e.place, e.code with | .var x _, _ | .mem true, .get x => some x | _, _ => none
    unless (c.ty matches .int 32 ..) && (plain a).isSome && (plain d).isSome && plain a != plain d do fail "asm"
    unless volatile && a.ty == .int 32 false && d.ty == a.ty do fail "asm"      -- (else it may be moved before its test)
    pure (.seq (← putValue a.ty a.place a.code (half 0)) (← putValue d.ty d.place d.code (half 1)))
  | _, [[], [], [(r, _)]] =>
    unless (← read).switches.contains "__AVX512F__" && (← read).switches.contains "__AVX512VL__" || (← read).switches.any (·.startsWith "SHAKE256_WIDTH=") do fail "asm"
    if (List.range 16).any (fun n => r == s!"xmm{n + 16}" && (text == clears "vpxord" "xmm" (n + 16) || text == clears "vpxord" "zmm" (n + 16))) ||
      (List.range 8).any fun n => r == s!"k{n}" && text == clears "kxorw" "k" n then pure .unset else fail "asm"
  | ".byte 0xc5, 0xf8, 0x77", [] => if (← read).switches.contains "__edge_target" then pure .unset else fail "asm"
  | _, [[], [("r", some { code := .num 0, ty := .int 32 .., .. })], [(r, _)]] =>
    unless (← read).switches.contains "__AVX512F__" && (List.range 16).any fun n => r == s!"xmm{n + 16}" && text == s!"vmovd \{%0, %%{r}|{r}, %0}" do fail "asm"
    pure (.set (← fresh) (.num 0))
  | _, outs :: ins :: more =>
    -- instructions by a table: the outputs' new values from the operands' values
    let ops := outs ++ ins
    let cons := ops.map (·.1)
    let some (_, _, clobbers, meaning) := asmTable.find? (fun row => row.1 == text && row.2.1 == cons) | fail s!"asm: {text} {cons}"
    unless (more.flatten.map (·.1)).filter (· != "memory") == clobbers do fail "asm: clobbers"
    let target := if text.startsWith "mulx" then "__BMI2__" else if cons.any (·.startsWith "=@cc") then "__aarch64__" else "__x86_64__"
    unless (← read).switches.contains target do fail "asm: another target"
    let es ← ops.mapM fun (_, e) => sure e "asm"
    outputs (es.take outs.length)
    let load := cons.contains "m"
    if load then if let [_, p, i, m] := es then spells (!cons.contains "i") p i m
    for ((e, c), k) in (es.zip cons).zipIdx do
      let bits := if c.startsWith "=@cc" || (text.splitOn s!"%w{k}").length > 1 then [32] else if c == "J" || c == "i" then [32, 64] else [64]
      unless load && k == 1 || e.ty.ty?.any (bits.contains ·.bits) do fail "asm: the width of an operand"
    let mut first : Array Code := #[]
    let mut vals : Array Code := #[]
    for (e, c) in es.zip cons do
      if c.startsWith "=" then vals := vals.push .unset; continue
      let v ← value e
      let v ← if v.ty.isPtr then pure v.code else convert u64 v
      still v
      let t ← fresh
      first := first.push (.set t v)
      vals := vals.push (.get t)
    let puts ← (es.zip (meaning vals.toList)).mapM fun (e, n) => putValue e.ty e.place e.code { ty := u64, code := n }
    pure (seqs (first.toList ++ puts))
  | _, _ => fail "asm"

def inLoop (goOn : Bool) (p : P Code) : P Code := do
  let s ← get
  modify ({ · with canBreak := true, canGoOn := goOn })
  let c ← p
  modify ({ · with canBreak := s.canBreak, canGoOn := s.canGoOn })
  pure c

def guarded (c body : Code) : Code := seqs [choice c .unset .brk, body]

def leaves : Code → Bool
  | .brk | .ret _ => true
  | .seq _ b => leaves b
  | _ => false

/-- Groups of statements of which each but the last ends in `break` or `return`. -/
def switch' : P Code := do
  expect "("; let e ← promote (← R.expr); expect ")"; expect "{"
  let (x, t) := (← fresh, ← intTy e.ty)
  let mut groups : Array (List Code × Bool × Code) := #[]
  for _ in [0:256] do
    if ← accept "}" then
      unless groups.pop.all (leaves ·.2.2) && (groups.filter (·.2.1)).size ≤ 1 do fail "a case goes on into the next"
      let test (l : List Code) := (l.map (Code.bin .eq t (.get x))).dropLast.foldr (.ite · (.num 1) ·) (.bin .eq t (.get x) l.getLast!)
      let other := ((groups.find? (·.2.1)).map (·.2.2)).getD .unset
      let chain := (groups.filter (!·.2.1)).foldr (fun g r => .ite (test g.1) g.2.2 r) other
      return .seq (.set x e.code) (.loop (.seq chain .brk) .unset)
    let mut labels := []
    let mut other := false
    for _ in [0:256] do
      if ← accept "default" then other := true
      else if ← accept "case" then
        let c@(.num _) ← convert e.ty (← R.cond) | fail "case"
        labels := labels ++ [c]
      else break
      expect ":"
    if labels.isEmpty != other then fail "case"
    let mut body := []
    for _ in [0:256] do
      if (← at' "case") || (← at' "default") || (← at' "}") then break
      body := body ++ [← inLoop false R.stmt]
    if groups.any fun g => g.1.any labels.contains then fail "case"
    groups := groups.push (labels, other, seqs body)
  fail "switch"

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
    return .loop (guarded c (← inLoop true R.stmt)) .unset
  if ← accept "do" then
    let b ← inLoop true R.stmt
    expect "while"; let c ← test; expect ";"
    return .loop b (choice c .unset .brk)
  if ← accept "for" then
    return ← within do
      expect "("
      let first ← if ← isDeclaration then declarations R else do
        let c ← if ← at' ";" then pure .unset else dropped (← R.expr)
        expect ";"; pure [.code c]
      let c ← if ← at' ";" then pure (.num 1) else truth (← R.expr)
      expect ";"
      let step ← if ← at' ")" then pure .unset else dropped (← R.expr)
      expect ")"
      pure (assemble (first ++ [.code (.loop (guarded c (← inLoop true (within R.stmt))) step)]))
  if ← accept "switch" then return ← switch' R
  if ← accept "break" then expect ";"; unless (← get).canBreak do fail "break"
                           return .brk
  if ← accept "continue" then expect ";"; unless (← get).canGoOn do fail "continue"
                              return .cont
  if ← accept "return" then
    let t := (← get).ret
    if t == .void then expect ";"; return .ret .unset
    let e ← R.expr
    expect ";"
    if t matches .struct _ then return .seq (← putValue t (.mem true) (.get 0) e) (.ret .unset)
    if let .vec n .. := t.bare then
      let w : Ty := ⟨64 * n, false, true⟩
      let l := (← lanesOf n e).zipIdx.map fun (c, k) => op .shl w (castTo U64 w c) (.num (64 * k))
      return .ret (l.tail.foldl (op .or w) l.head!)
    return .ret (← convert t e)
  if ← accept "__asm__" then
    return ← assembly R ((← accept "volatile") || (← accept "__volatile__"))
  let c ← dropped (← R.expr)
  expect ";"
  pure c

/-- With `restrict`: each pointer is held to its declared length, and what is written is apart from the rest. -/
def promises (ps : List (Param × Nat)) : List Code :=
  let ps := ps.filter (·.1.ty.isPtr)
  let fixed (p : Param) := match p.ty.bare with | .ptr t => t.isConst | _ => false
  if !ps.any (·.1.restrict) then [] else
  ps.map (fun (p, x) => .set x (.narrow (.get x) (match p.len with
    | some n => .ite (.bin .lt U64 (.span (.get x)) (.num n)) (.span (.get x)) (.num n)
    | none => .span (.get x)))) ++
  ps.zipIdx.flatMap fun ((p, x), i) => (ps.drop (i + 1)).filterMap fun (q, y) =>
    if (p.restrict || q.restrict) && !(fixed p && fixed q) then some (.apart (.get x) (.span (.get x)) (.get y) (.span (.get y))) else none

/-- The bodies that `empty:` may leave out. -/
def pinned : List (String × String) := [("burn", "char * last = 0 ; for ( int i = 0 ; i < 8 ; i ++ ) { char * p = __builtin_alloca ( opaque ( 2048 ) ) ; __asm__ ( \"\" : \"+r\" ( p ) ) ; " ++
  "wipe ( p , last ? ( uintptr_t ) last - ( uintptr_t ) p : 2048 ) ; last = p ; } }"), ("nothing", "__asm__ ( \"\" ) ; }")]

def definition (x : Tok) (t : CT) (storage : String) (ps : List Param) : P Unit := do
  let .func ret _ := t | fail "function"
  declareFunc x t storage
  let empty := (← read).switches.contains ("empty:" ++ x.text) && ret == .void && ps.isEmpty      -- a function that a switch names is not read, if it has the text that is pinned
  let pin := pinned.lookup x.text
  let x := { x with text := ← linked x.text }
  if ((ret matches .vec ..) || ps.any (·.ty.bare matches .vec ..)) && storage != "static" then fail "a function of vectors"
  if (← get).funcs.any (·.1 == x.text) || (builtin x.text []).isSome || ["memcpy", "memmove", "memset", "__builtin_memcpy", "__builtin_memset", "xgetbv"].contains x.text then fail s!"{x.text} is defined twice"
  let hidden := (ret matches .struct _).toNat
  let body (taken : List Nat) : P Code := within do
    modify ({ · with inside := true, taken, found := [], ret, current := x.text, decls := ps.length, slots := .replicate hidden "", strict := ps.any (·.restrict),
                      finds := false, positive := [], counts := [], held := [], lanesUsed := [], worded := [], saver := false, params := hidden + ps.length, temps := [] })
    let xs ← ps.mapM fun p => do fresh (← sure p.name "a parameter without a name").text (match p.ty.bare with | .vec n .. => n | _ => 1)
    let mut first := (promises (ps.zip xs)).map Item.code
    for ((p, x), d) in (ps.zip xs).zipIdx do
      if p.ty.bare matches .vec .. then modify fun s => { s with lanesUsed := x :: s.lanesUsed }
      if p.ty.bare matches .struct _ then
        let (y, n) := (← fresh p.name.get!.text, ← sizeOf' p.ty)
        declare p.name.get! (.obj y p.ty)
        first := first ++ [.object y (.num n) (p.ty.align (← get).layouts), .code (.copy false (.get y) (.get x) (.num n))]
        continue
      if !taken.contains d then declare p.name.get! (.var x d p.ty); continue
      let (y, n) := (← fresh p.name.get!.text, ← sizeOf' p.ty)
      declare p.name.get! (.obj y p.ty)
      first := first ++ [.object y (.num n) n, .code (.store n (.get y) (.get x))]
    expect "{"
    if empty then
      let mut (depth, text) := (1, [])
      for _ in [0:4096] do
        if depth = 0 then break
        let t ← next
        text := t.text :: text
        if t.is "{" then depth := depth + 1 else if t.is "}" then depth := depth - 1
      unless pin == some (" ".intercalate text.reverse) do fail "a function that is not read has changed"
    let c ← if empty then pure .unset else items R
    let (s, w) := (← get, (← fx c).writes)
    unless s.counts.all (w.count · == 1) do fail "an array whose length may be 0"
    if s.held.any (s.lanesUsed.contains ·.1) then fail "a vector that keeps a word is used as a vector"
    unless s.worded.isEmpty do fail "a pointer is kept in a word"
    modify ({ · with inside := false, strict := false, finders := (if s.finds then [x.text] else []) ++ s.finders,
                     stricts := (if s.strict then [x.text] else []) ++ s.stricts, savers := (if s.saver then [x.text] else []) ++ s.savers })
    pure (assemble (s.temps.map (fun t => .object t.1 (.num t.2.1) t.2.2) ++ first ++ [.code c]))
  let s ← get
  let mut c ← body []
  let found := (← get).found
  unless found.isEmpty do
    set s
    c ← body found
    unless (← get).found.isEmpty do fail "address"
  let e ← fx c
  let lanes := (ps.map fun p => match p.ty.bare with | .vec n .. => n | _ => 1).sum
  modify fun s => { s with funcs := s.funcs.push (x.text, ⟨hidden + lanes, s.slots.size, c⟩, x.sys, s.slots.toList),
                           touches := (s.temps.foldl (fun k t => k.erase s!"#{t.1}") s.touches).insert x.text
                             (e.loads, storesOut s.touches (List.range hidden ++ objects c) c) }

/-- One declaration at the level of files; false at the end of the text. -/
def top : P Bool := do
  if (← get).pos ≥ (← read).toks.size then return false
  let start := (← get).pos
  modify ({ · with inlining := [] })
  let s ← R.spec
  let apart := (← get).inlining == ["noinline"] && !((← read).toks.extract start (← get).pos).any (·.text == "{")
  if ← accept ";" then return true
  let d ← R.declarator
  if let (true, some x, some ps) := (← at' "{", d.name, d.params) then
    unless s.align = 0 && s.storage != "typedef" do fail "function"
    if apart then modify fun s => { s with apart := x.text :: (s.unit ++ x.text) :: s.apart }
    definition R x (d.wrap s.ty) s.storage ps
    return true
  discard (declaration R s d)
  for _ in [0:256] do
    unless ← accept "," do break
    discard (declaration R s (← R.declarator))
  expect ";"
  return true
def unit : P Unit := whileTrue (top R) (2 ^ 20)
end

def parsers : Nat → Rec
  | 0 => let no {α : Type} : P α := fail "nested too deeply"
    ⟨no, no, no, fun _ => no, no, no, no, fun _ _ => no, no, no⟩
  | n + 1 => let R := parsers n
    ⟨expression R, assignment R, conditional R, binary R, unary R, specifiers R, declarator R, initialiser R, statement R, blockValue R⟩

def named : Code → List String
  | .fn f => [f]
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .ret a | .load _ a | .probe _ a | .alloca a => named a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b | .store _ a b | .call a b => named a ++ named b
  | .ite a b c | .copy _ a b c | .fill a b c => named a ++ named b ++ named c
  | .apart a b c d => named a ++ named b ++ named c ++ named d
  | _ => []

/-- Whether the frame has a part of variable size. -/
def grows : Code → Bool
  | .alloca _ => true
  | .scope _ a _ b => !(a matches .num _) || grows b
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .ret a | .load _ a | .probe _ a => grows a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .store _ a b | .call a b => grows a || grows b
  | .ite a b c | .copy _ a b c | .fill a b c => grows a || grows b || grows c
  | .apart a b c d => grows a || grows b || grows c || grows d
  | _ => false

/-- The functions that are named otherwise than in a call. -/
def pointed : Code → List String
  | .fn f => [f]
  | .call (.fn _) a | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .ret a | .load _ a | .probe _ a | .alloca a => pointed a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b | .store _ a b | .call a b => pointed a ++ pointed b
  | .ite a b c | .copy _ a b c | .fill a b c => pointed a ++ pointed b ++ pointed c
  | .apart a b c d => pointed a ++ pointed b ++ pointed c ++ pointed d
  | _ => []

structure Reading where
  prog : Program
  vars : List (String × List String)      -- the names of the variables of each function
  data : List String
  types : List (String × CT)              -- of all functions that are declared

/-- One translation unit f; `files` may be included.  (Arrays are built anew from lists here and in `tokens`, so that the copy in Small/Read finds entries fast.) -/
def oneUnit (switches : List String) (files : List (String × Array (Array Tok))) (units : Nat) (s : S) (f : String × Array (Array Tok)) : Except String S := do
  let toks ← tokens switches (f :: files)
  let shared := s.names.filter fun x e => match e with
    | .func _ => !s.statics.contains (s.unit ++ x)
    | .glob .. => x.startsWith "fastp" && !s.hidden.contains (s.unit ++ x)
    | _ => false
  pure (← ((unit (parsers 1000)).run ⟨toks.toList.toArray, switches⟩).run { s with pos := 0, ahead := toks.toList, names := shared, foreign := if f.1 == "driver.c" then [] else shared.keys, enums := [], unit := if units = 1 then "" else f.1 ++ ":" }).2

/-- The first `units` files are the translation units; objects are defined before they are used. -/
def allUnits (switches : List String) (files : List (String × String)) (units : Nat) : Except String S := do
  let files ← files.mapM lexed
  (files.take units).foldlM (oneUnit switches (files.drop units) units) {}

/-- Functions of system headers that nothing names are left out. -/
def kept (s : S) : List (String × Func × Bool × List String) :=
  (s.funcs.foldr (fun f (kept : List _ × List String) =>
    if f.2.2.1 && !kept.2.contains f.1 then kept else (f :: kept.1, (named f.2.1.body).eraseDups ++ kept.2)) ([], [])).1

/-- The checks across all units, and the program -/
def finish (s : S) : Except String Program := do
  -- a pointer to a member has lost may_alias: what holds more than words lies alone over words that nothing else reads
  if s.overlaid.any fun (j, i, mixed) => mixed && (s.opened.contains j || s.overlaid.any fun y => y.1 == j && y.2.1 != i) then throw "words are read under a structure that holds more than words"
  let calls := s.funcs.toList.map fun f => (f.1, (named f.2.1.body).eraseDups)
  unless s.statics.all fun f => (calls.lookup f).isSome || f.startsWith "_mm" do throw "a static function is not defined"
  -- under restrict, pointers come from the parameters only, in all that is called too
  let mut todo := s.stricts
  let mut seen := []
  for _ in [0:2 ^ 20] do
    let f :: r := todo | break
    let some l := calls.lookup f | throw s!"{f} is called under restrict"
    if s.finders.contains f then throw s!"{f} finds a pointer under restrict"
    todo := l.filter (!seen.contains ·) ++ r
    seen := l ++ seen
  unless todo.isEmpty do throw "too many calls to follow"
  -- clang takes rbx or x19 for the base of a frame that grows, clobbered or not: no such frame may hold an instruction that clears them
  unless s.savers.all s.apart.contains do throw "a function that clears saved registers may be inlined"
  if !s.savers.isEmpty then
    let tables := s.data.toList.flatMap fun d => d.2.filterMap fun | .val _ (.fn f) => some f | _ => none
    todo := s.savers ++ (tables ++ s.funcs.toList.flatMap fun f => pointed f.2.1.body).filter (!s.apart.contains ·)
    seen := todo
    for _ in [0:2 ^ 20] do
      let f :: r := todo | break
      if s.funcs.any fun g => g.1 == f && grows g.2.1.body then throw s!"saved registers are cleared in the frame of {f}, which grows"
      let l := ((calls.lookup f).getD []).filter fun g => !seen.contains g && !s.apart.contains g
      todo := l ++ r
      seen := l ++ seen
    unless todo.isEmpty do throw "too many calls to follow"
  pure ⟨(kept s).map fun f => (f.1, f.2.1), s.data.toList⟩

/-- The program with the names of variables and data and the types of functions -/
def reading (switches : List String) (files : List (String × String)) (units := 1) : Except String Reading := do
  let s ← allUnits switches files units
  pure ⟨← finish s, (kept s).map fun f => (f.1, f.2.2.2), s.dataNames.toList,
    (s.names.toList.filterMap fun | (x, .func t) => some (x, t) | _ => none).mergeSort (·.1 ≤ ·.1)⟩

/-- The program of the texts; the empty one if they are refused. -/
def Program.ofC (switches : List String) (files : List (String × String)) (units := 1) : Program :=
  match allUnits switches files units >>= finish with
  | .ok r => r
  | .error _ => ⟨[], []⟩

end NistP.Edge.C
