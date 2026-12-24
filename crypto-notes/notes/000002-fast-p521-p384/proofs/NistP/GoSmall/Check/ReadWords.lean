import NistP.Edge.Core
/-!
# Reading the word code of a Go package

This is the (trusted) reading of functions of a package as `Code`.  They come as trees, in which Go's parser and type checker have resolved names,
types, constants and methods, for Go 1.22 or later (`Words/dump/main.go`).  It is taken for granted that nothing writes the variables of the package that are read.
What is not listed here is refused.

* Integers wrap, and shifts are Go's.  What panics is stuck; so is a cut of a slice beyond its length.
* Arrays and structures lie in memory, and are copied where Go copies them (those with unread fields never).  A pointer or a slice is a pointer whose bounds are its
  object.  A field that is not made of 64-bit words cannot be read, but for one of a variable of the package that is written `&name`, `[]T{..}`, `true` or `false`;
  it can be compared with nil if it is written `&name` or `nil`.
* Variables of the package are constant data.  A method that is called on one is read as a copy, `T.m@name`, whose receiver is this variable
  (or embeds a pointer to it).  So is a function that is given `true` or `false`, for this value of the parameter.
* Two results of 64 bits are one number of 128 bits.  Other results than one or two integers go through hidden pointers, which come first.
  A function that returns a pointer returns its first parameter.  Behind other results, it is the first parameter of that type, which is not used otherwise;
  if it may be set to nil, what comes back is stuck at any use.  A function is read before those that call it, so there is no recursion.
* A call that may write memory stands beside no operand that reads memory outside a call.
* `a, b, c = f(T{}, a, b, c)` does nothing if the body of `f` is the return of its last three (or more) parameters.
* A function without a body is assembly: it has no code here, no result, words and pointers to whole objects as parameters, and may write what its pointers reach.
* `math/bits` and `encoding/binary` are the text `Words/go.txt`, which alone has numbers of 128 bits, `bit` (its argument, which has to be 0 or 1), `trailing` and `leading`.
-/
namespace NistP.GoSmall.Words
open NistP.Edge

/-! ## Trees -/

/-- Types, and lists of fields. -/
inductive T where
  | int (bits : Nat) (signed : Bool) | bool | void | embedded (name : String)      -- void: not read; embedded: a pointer to this structure
  | array (n : Nat) (e : T) | ptr (e : T) | slice (e : T) | struct (name : String) (fields : T)
  | nil | cons (a rest : T)
  deriving DecidableEq, Inhabited

inductive O where
  | add | sub | mul | div | mod | and | or | xor | shl | shr | andNot | both | either | eq | ne | lt | le | gt | ge
  deriving DecidableEq

inductive BuiltIn where
  | len | min | max | clear | copy | bit | trailing | leading
  deriving DecidableEq

/-- Expressions, statements and lists of them.  Variables have numbers, fields their places. -/
inductive X where
  | num (t : T) (v : Int) | truth (b : Bool) | var (x : Nat) | glob (name : String) | field (a : X) (i : Nat) | index (a i : X) | cut (a low high room : X)
  | addr (a : X) | deref (a : X) | not (a : X) | neg (a : X) | flip (a : X) | bin (o : O) (a b : X) | conv (t : T) (a : X)
  | lit (t : T) (items : X) | item (k : Nat) (a : X) | builtIn (f : BuiltIn) (args : X) | call (f : String) (receiver args : X)
  | block (l : X) | run (a : X) | brk | cont | decl (xs : List Nat) (t : T) | ite (first c a b : X) | ret (l : X)
  | range (key value a body : X) | loop (first c last body : X) | change (o : O) (a b : X) | assign (declares : Bool) (l r : X) | new (x : Nat)
  | none | other (place : String) | nil | cons (a rest : X)
  deriving DecidableEq

structure Decl where
  name : String
  receiver : List (Nat × T)
  params : List (Nat × T)
  results : List (Nat × T)
  named : Bool
  body : X

structure Package where
  vars : List (String × X)
  funcs : List Decl

/-! ## Types -/

def T.unit : T → Nat
  | .int n _ => n / 8 | .array _ e => e.unit | .struct .. => 8 | _ => 0
def T.bytes : T → Nat
  | .int n _ => n / 8 | .array n e => n * e.bytes | .struct _ l => l.bytes
  | .cons t r => (if t.unit = 8 then t.bytes else 0) + r.bytes
  | _ => 0
/-- Some of it is not read. -/
def T.partly : T → Bool
  | .int .. | .nil => false | .array n e => n == 0 || e.partly | .struct _ l => l == .nil || l.partly
  | .cons t r => t.unit != 8 || t.partly || r.partly
  | _ => true
/-- The place and type of field `i`. -/
def T.field : T → Nat → Nat × T
  | .cons t _, 0 => (0, if t.unit = 8 ∨ t matches .embedded _ then t else .void)
  | .cons t r, i + 1 => let x := r.field i; ((if t.unit = 8 then t.bytes else 0) + x.1, x.2)
  | _, _ => (0, .void)
def T.whole (t : T) : Bool := t matches .array .. | .struct ..
def T.refers (t : T) : Bool := t matches .ptr _ | .slice _
def T.word (t : T) : Bool := t matches .int 64 _
def T.same : T → T → Bool
  | .struct _ a, .struct _ b => a == b
  | a, b => a == b

def int : T := .int 64 true
def i64 : Ty := ⟨64, true, true⟩
def u64 : Ty := ⟨64, false, true⟩
def u128 : Ty := ⟨128, false, true⟩

def pairs : List Code → List Code
  | a :: b :: r => .seq a b :: pairs r
  | l => l
theorem pairs_length : ∀ l, (pairs l).length ≤ l.length
  | _ :: _ :: r => by have := pairs_length r; simp only [pairs, List.length_cons]; omega
  | [] | [_] => Nat.le_refl _
/-- One after the other. -/
def seqs : List Code → Code
  | [] => .unset
  | [a] => a
  | a :: b :: r => seqs (.seq a b :: pairs r)
termination_by l => l.length
decreasing_by have := pairs_length r; simp only [List.length_cons]; omega

structure E where
  code : Code                      -- the value; of an array or a structure, the address
  ty : T
  const : Option Int := none
  place : Option Code := none      -- the address of an integer
  parts : List (Code × T) := []    -- several results, after `code`
  own : Bool := false              -- surely lies in or points to an object of this function
  fresh : Bool := false            -- an object that nothing else names
  static : Option String := none   -- this variable of the package, or its address
  via : Option String := none      -- the variable to which the embedded pointer points
  fixed : Bool := false            -- lies in or points to constant data
  finds : Bool := false            -- memory is read to find the place
  reads : Bool := false
  writes : Bool := false
  calls : Bool := false

structure Sig where
  params : List T
  results : List T
  writes : Bool
  gone : Bool
  deriving Inhabited

/-- The results go through hidden pointers. -/
def hidden : List T → Bool
  | [] => false
  | [t] => t.whole
  | l => l.length > 2 || !l.all T.word

/-- The parameter that comes back behind other results, and these. -/
def back (params results : List T) : Option Nat × List T :=
  match results.getLast? with
  | some t@(.ptr _) => if results.length > 1 then (some (params.idxOf t), results.dropLast) else (none, results)
  | _ => (none, results)

/-- What has been read. -/
structure Known where
  globals : List (String × E) := []
  links : List ((String × Nat) × E) := []
  data : List (Nat × List Init) := []
  sigs : List (String × Sig) := []
  funcs : List (String × Func) := []
  echoes : List (String × Nat) := []      -- functions that return their last n parameters and do nothing else

/-- Within a function. -/
structure S where
  vars : Nat
  names : List (Nat × E)
  results : List T
  named : List E
  first : Option Code
  again : Option Nat := none      -- the parameter that comes back
  gone : Bool := false
  writes : Bool
  born : Option (Nat × Nat × Nat)

abbrev R := StateT S (Except String)

def fresh : R Nat := modifyGet fun s => (s.vars, { s with vars := s.vars + 1 })
def bind (x : Nat) (e : E) : R Unit := modify fun s => { s with names := (x, e) :: s.names }
def declare (x : Nat) (t : T) (own : Bool) : R Nat := do let v ← fresh; bind x { code := .get v, ty := t, own }; pure v
def writeTo (e : E) : R Unit := unless e.own do modify ({ · with writes := true })

/-! ## Expressions -/

def constant (t : T) (v : Int) : Except String E :=
  match t with
  | .int n s => let u : Ty := ⟨n, s, true⟩; if u.val (u.pat v) = v then pure { code := .num (u.pat v), ty := t, const := v } else throw "constant"
  | _ => throw "constant"

def as (t : T) (e : E) : R E := if e.ty.same t then pure { e with ty := t } else throw "type"

def integer (e : E) : R Ty :=
  match e.ty with
  | .int n s => pure ⟨n, s, true⟩
  | _ => throw "an integer is expected"

def beside (l : List E) (code : Code) (t : T) : R E := do
  if l.zipIdx.any fun a => a.1.writes && l.zipIdx.any fun b => b.1.reads && a.2 != b.2 then throw "order of evaluation"
  unless l.all (·.parts.isEmpty) do throw "several values"
  pure { code, ty := t, finds := l.any (·.reads), reads := l.any (·.reads), writes := l.any (·.writes), calls := l.any (·.calls) }

/-- Sums, products and left shifts of narrow integers are the low bits of those of words. -/
def bin (o : Op) (t : Ty) (a b : Code) : Code :=
  if t.bits < 64 && [Op.add, .sub, .mul, .shl].contains o then .cast u64 t (.bin o u64 a b) else .bin o t a b
def ones (t : Ty) : Code := .num (2 ^ t.bits - 1)

/-- Go's shift: a negative count panics, a large one shifts all bits out. -/
def shifted (left : Bool) (t c : Ty) (x s : Nat) (a b : Code) : Code :=
  let far := if !left && t.signed then .bin .shr t (.get x) (.num (t.bits - 1)) else Code.num 0
  let go := Code.ite (.bin .lt c (.get s) (.num t.bits)) (bin (if left then .shl else .shr) t (.get x) (.get s)) far
  .seq (.set x a) (.seq (.set s b) (if c.signed then .ite (.bin .lt c (.get s) (.num 0)) .stop go else go))

def operate (o : O) (a b : E) : R E := do
  if o = .both ∨ o = .either then
    let (a, b) := (← as .bool a, ← as .bool b)
    if a.code = .num (if o = .either then 1 else 0) then return a
    return ← beside [a, b] (if o = .both then .ite a.code b.code (.num 0) else .ite a.code (.num 1) b.code) .bool
  if o = .shl ∨ o = .shr then
    let (t, c) := (← integer a, ← integer b)
    if b.const.any fun y : Int => 0 ≤ y ∧ y < t.bits then return ← beside [a, b] (bin (if o = .shl then .shl else .shr) t a.code b.code) a.ty
    return ← beside [a, b] (shifted (o = .shl) t c (← fresh) (← fresh) a.code b.code) a.ty
  let b ← as a.ty b
  if (a.ty matches .array _ (.int 64 _)) ∧ (o = .eq ∨ o = .ne) then
    let (x, y) := (← fresh, ← fresh)
    let word (v i : Nat) := Code.load 8 (.step 8 u64 (.get v) (.num i))
    let differ := (List.range (a.ty.bytes / 8)).foldl (fun c i => Code.bin .or u64 c (.bin .xor u64 (word x i) (word y i))) (.num 0)
    return ← beside [a, b] (seqs [.set x a.code, .set y b.code, .bin (if o = .eq then .eq else .ne) u64 differ (.num 0)]) .bool
  let t ← integer a
  if let some c := [(O.eq, Op.eq), (.ne, .ne), (.lt, .lt), (.le, .le), (.gt, .gt), (.ge, .ge)].lookup o then return ← beside [a, b] (.bin c t a.code b.code) .bool
  if let some c := [(O.add, Op.add), (.sub, .sub), (.mul, .mul), (.div, .div), (.mod, .mod), (.and, .and), (.or, .or), (.xor, .xor)].lookup o then
    return ← beside [a, b] (bin c t a.code b.code) a.ty
  beside [a, b] (.bin .and t a.code (.bin .xor t b.code (ones t))) a.ty      -- &^

def element (t : T) : R T :=
  match t with
  | .array _ e | .slice e | .ptr (.array _ e) => if e.partly then throw "elements that are not read" else pure e
  | _ => throw "an array or a slice is expected"

def length (a : E) (p : Code) : R Code := do
  let e ← element a.ty
  match a.ty with
  | .array n _ | .ptr (.array n _) => pure (.num n)
  | _ => pure (if e.bytes = 1 then .span p else .bin .div u64 (.span p) (.num e.bytes))

/-- What lies at the address `p`. -/
def lying (p : E) (t : T) : R E := do
  if t.bytes = 0 then throw "a value that is not read"
  let p := { p with ty := t, finds := p.reads, reads := p.reads || !p.fixed }
  pure (if t.whole then { p with code := .narrow p.code (.num t.bytes) } else { p with code := .load t.bytes p.code, place := p.code })

/-- An array as the place where it lies. -/
def E.there (a : E) : E := if a.ty.whole then { a with reads := a.finds } else a

def step (a i : E) : R E := do
  let t ← integer i
  if t.signed && t.bits < 64 then throw "index"      -- a negative index is read as a large one
  pure { ← beside [a.there, i] (.step (← element a.ty).bytes { t with signed := false } a.code i.code) a.ty with own := a.own, fixed := a.fixed }

def cut (a i : E) (j : Option E) : R E := do
  let t := T.slice (← element a.ty)
  let some j := j | pure { ← step a i with ty := t }
  let (s, x) := (← fresh, ← fresh)
  let p ← step { a.there with code := .set s a.code } i
  let q ← step { code := .get s, ty := a.ty } j
  pure { ← beside [p, q] (.narrow (.set x p.code) (.bin .sub ⟨64, false, false⟩ (.span (.get x)) (.span q.code))) t with own := a.own, fixed := a.fixed }

/-- A copy that nothing else names. -/
def copied (e : E) : R E := do
  if e.fresh || !e.ty.whole then return e
  unless e.ty.unit == 8 && !e.ty.partly do throw "a copy of narrow elements"
  pure { e with code := .copy false (.alloca (.num e.ty.bytes)) e.code (.num e.ty.bytes), own := true, fresh := true, static := none, fixed := false }

def field (K : Known) (a : E) (i : Nat) : R E := do
  let l ← match a.ty with | .struct _ l | .ptr (.struct _ l) => pure l | _ => throw "field"
  if let some e := a.static.bind fun g => K.links.lookup (g, i) then return e
  match l.field i, a.via.bind (K.globals.lookup ·) with
  | (_, .embedded n), some g@{ ty := .struct m _, .. } => if n = m then pure { g with ty := .ptr g.ty } else throw "embedded"
  | (off, u), _ => lying { a.there with code := .step 1 i64 a.code (.num off), static := none, via := none, fresh := false } u

def address (a : E) : R E := do
  if let some p := a.place then return { a with code := .narrow p (.num a.ty.bytes), ty := .ptr a.ty, place := none, reads := a.finds }
  unless a.ty.whole do throw "the address of a variable"
  pure { a.there with ty := .ptr a.ty, fresh := false }

def convert (t : T) (a : E) : R E :=
  match t, a.ty with
  | .int n s, .int m r =>
    let k := Code.num (64 - m)
    beside [a] (if m = n then a.code else if r && m < 64 && n == 64 then .bin .shr i64 (.bin .shl u64 a.code k) k else .cast ⟨m, r, true⟩ ⟨n, s, true⟩ a.code) t
  | .ptr p, .slice _ => if p.partly then throw "conversion" else pure { a with code := .narrow a.code (.num p.bytes), ty := t }
  | .array .., .slice _ => lying a t
  | .ptr p, .ptr q => if p.same q then pure { a with ty := t } else throw "conversion"
  | _, _ => as t a

def builtIn : BuiltIn → List E → R E
  | .len, [a] => do let c ← length a a.code; if c matches .num _ then throw "len" else beside [a] c int      -- else it is a constant
  | f@.min, [a, b] | f@.max, [a, b] => do
    let (t, b, x, y) := (← integer a, ← as a.ty b, ← fresh, ← fresh)
    pure { ← beside [a, b] (.ite (.bin (if f matches .min then .lt else .gt) t (.set x a.code) (.set y b.code)) (.get x) (.get y)) a.ty with calls := true }
  | .clear, [a@{ ty := .slice _, .. }] => do
    let t ← fresh
    writeTo a
    pure { ← beside [a] (.fill (.set t a.code) (.num 0) (.span (.get t))) .void with writes := true }
  | .copy, [a@{ ty := .slice _, .. }, b] => do
    let (b, s, t, x, y) := (← as a.ty b, ← fresh, ← fresh, ← fresh, ← fresh)
    writeTo a
    let n := Code.ite (.bin .lt u64 (.set x (.span (.get s))) (.set y (.span (.get t)))) (.get x) (.get y)
    pure { ← beside [a, b] (.copy true (.set s a.code) (.set t b.code) n) .void with writes := true }
  | .bit, [a] => beside [a] (.bin .add ⟨1, false, false⟩ a.code (.num 0)) a.ty
  | .trailing, [a] => beside [a] (.bin .ctz u64 a.code (.num 0)) int
  | .leading, [a] => beside [a] (.bin .clz u64 a.code (.num 0)) int
  | _, _ => throw "built-in function"

def call (f : String) (g : Sig) (args : List E) : R E := do
  unless args.length == g.params.length do throw "arguments"
  let args ← (g.params.zip args).mapM fun (t, a) => as t a
  if g.writes then (args.filter (·.ty.refers)).forM writeTo
  let (again, results) := back g.params g.results
  let ts ← if hidden results then results.mapM fun _ => fresh else pure []
  let room := (ts.zip results).map fun (x, t) => Code.set x (.alloca (.num t.bytes))
  let y ← if again.isSome then fresh else pure 0
  let e ← beside args (.call (.fn f) ((room ++ args.zipIdx.map fun ((a : E), i) => if again == some i then Code.set y a.code else a.code).foldr .arg .nil)) .void
  let e := { e with writes := e.writes || g.writes, calls := true }
  if let (some _, some t@(.ptr p)) := (again, g.results.getLast?) then
    let last := (if g.gone then .num 0 else Code.narrow (.get y) (.num p.bytes), t)
    if hidden results then return { e with parts := (ts.zip results).map (fun (x, t) => (if t.whole then .get x else .load 8 (.get x), t)) ++ [last] }
    let [m] := results | throw "results"
    let x ← fresh
    return { e with code := .set x e.code, parts := [(.get x, m), last] }
  match results, ts with
  | [], _ => pure e
  | [t], [] => pure { e with ty := t, own := t.refers && args.head?.any (·.own) }
  | [t], x :: _ => pure { e with code := .seq e.code (.get x), ty := t, own := true, fresh := true }
  | [m, n], [] =>
    let x ← fresh
    pure { e with code := .set x e.code, parts := [(.cast u128 u64 (.get x), m), (.bin .shr u128 (.get x) (.num 64), n)] }
  | l, _ => pure { e with parts := (ts.zip l).map fun (x, t) => (if t.whole then .get x else .load 8 (.get x), t) }

/-- The name of the copy for this receiver and these truth values. -/
def key (f : String) (static : Option String) (fixed : List (Nat × Nat)) : String :=
  static.elim f (s!"{f}@{·}") ++ String.join (fixed.map fun (i, n) => s!"#{i}={n}")

def invoke (K : Known) (f : String) (receiver : Option E) (args : List E) : R E := do
  let fixed := args.zipIdx.filterMap fun (a, i) => match a.ty, a.code with | .bool, .num n => some (i, n) | _, _ => none
  let k := key f (receiver.bind fun a => a.static <|> a.via) fixed
  let some g := K.sigs.lookup k | throw (if (K.echoes.lookup f).isSome then "echo" else "?" ++ k)
  call k g ((receiver.filter (·.static.isNone)).toList ++ (args.zipIdx.filter fun a => (fixed.lookup a.2).isNone).map (·.1))

def store (p : Code) (v : E) : Code := if v.ty.whole then .copy true p v.code (.num v.ty.bytes) else .store v.ty.bytes p v.code

/-- The place and type of item `k` of a literal. -/
def slot (t : T) (k : Nat) : Except String (Nat × T) :=
  match t with
  | .array n e => if k < n then pure (k * e.bytes, e) else throw "literal"
  | .struct _ l => pure (l.field k)
  | _ => throw "literal"

def made (t : T) (l : List (Nat × E)) : R E := do
  let x ← fresh
  unless t.unit == 8 do throw "literal"
  let code := seqs (.fill (.set x (.alloca (.num t.bytes))) (.num 0) (.num t.bytes) :: l.map (fun (o, e) => store (.step 1 i64 (.get x) (.num o)) e) ++ [.get x])
  pure { ← beside (l.map (·.2)) code t with own := true, fresh := true }

mutual
def expr (K : Known) : X → R E
  | .num t v => constant t v
  | .truth b => pure { code := .num b.toNat, ty := .bool }
  | .var x => do let some e := (← get).names.lookup x | throw "variable"      -- not the parameter that comes back
                 pure { e with reads := e.ty.whole }
  | .glob g => (K.globals.lookup g).elim (throw ("$" ++ g)) pure
  | .field a i => do field K (← expr K a) i
  | .index a i => do let a ← expr K a; lying (← step a (← expr K i)) (← element a.ty)
  | .cut a i j k => do
    let a ← expr K a
    unless k = .none ∨ k = j ∧ !a.calls do throw "capacity"      -- the capacity is the length
    let low ← expr K i
    let high ← expr K j
    if high.calls ∧ k ≠ .none then throw "capacity"
    cut a (← if i = .none then constant int 0 else pure low) (if j = .none then none else high)
  | .addr a => do address (← expr K a)
  | .deref a => do let a ← expr K a; match a.ty with | .ptr t => lying a t | _ => throw "pointer"
  | .not a => do let a ← as .bool (← expr K a); beside [a] (match a.code with | .num n => .num (1 - n) | c => .bin .xor ⟨1, false, true⟩ c (.num 1)) .bool
  | .neg a => do let a ← expr K a; beside [a] (bin .sub (← integer a) (.num 0) a.code) a.ty
  | .flip a => do let a ← expr K a; let t ← integer a; beside [a] (.bin .xor t a.code (ones t)) a.ty
  | .bin .ne (.field a i) (.num .void 0) => do
    let some g := (← expr K a).static | throw "nil"
    match K.links.lookup (g, i) with
    | some { ty := .ptr p, .. } => pure { code := .num (p != .void).toNat, ty := .bool }
    | _ => throw "nil"
  | .bin o a b => do let a ← expr K a; operate o a (← expr K b)
  | .conv t a => do convert t (← expr K a)
  | .lit t l => do made t (← items K t 0 l)
  | .builtIn f l => do builtIn f (← exprs K l)
  | .call f r l => do let a ← expr K r; invoke K f (if r = .none then none else a) (← exprs K l)
  | .none | .new _ => pure { code := .stop, ty := .void }
  | _ => throw "expression"

def exprs (K : Known) : X → R (List E)
  | .cons a r => do let a ← expr K a; pure (a :: (← exprs K r))
  | .nil => pure []
  | _ => throw "list"

/-- The values in a literal, with their places. -/
def items (K : Known) (t : T) (off : Nat) : X → R (List (Nat × E))
  | .cons (.item k (.lit u l)) r => do
    let (o, v) ← slot t k
    unless u.same v do throw "literal"
    let l ← items K u (off + o) l
    pure (l ++ (← items K t off r))
  | .cons (.item k a) r => do
    let (o, u) ← slot t k
    let a ← as u (← expr K a)
    if u.bytes = 0 then throw "a field that is not read"
    pure ((off + o, a) :: (← items K t off r))
  | .nil => pure []
  | _ => throw "list"
end

/-! ## Statements -/

/-- What follows the code is not reached. -/
def leaves : Code → Bool
  | .ret _ => true
  | .seq _ b | .scope _ _ _ b | .ite (.num 1) b _ => leaves b
  | _ => false

/-- The values of a list of expressions, or of one call with several results. -/
def values (l : List E) : List E × Code :=
  match l with
  | [e@{ parts := _ :: _, .. }] => (e.parts.map fun (code, ty) => { code, ty, own := !ty.refers, fresh := !ty.refers, writes := e.writes, reads := e.reads }, e.code)
  | l => (l, .unset)

/-- A variable with the value zero. -/
def zero (x : Nat) (t : T) : R Code := do
  let v ← declare x t t.whole
  if t matches .int .. | .bool then return .set v (.num 0)
  unless t.whole && t.bytes > 0 && t.bytes ≤ 2 ^ 20 do throw "type of a variable"
  if t.unit = 8 then return .fill (.set v (.alloca (.num t.bytes))) (.num 0) (.num t.bytes)
  if (← get).born.isSome then throw "two narrow arrays"
  modify fun s => { s with born := some (v, t.bytes, t.unit) }
  pure (.fill (.get v) (.num 0) (.num t.bytes))

/-- `l = r`: first the places and the values, then the assignments. -/
def assign (l : List (Option E)) (r : List E) : R Code := do
  let (vs, before) := values r
  unless l.length == vs.length do throw "assignment"
  discard (beside ((l.filterMap id).map (fun e => { e with reads := e.finds }) ++ (if before = .unset then r else vs.take 1)) .unset .void)
  let parts ← (l.zip vs).mapM fun (x, v) => do
    let some x := x | return ([], v.code, [])
    let v ← as x.ty v
    if v.ty.whole && v.ty.partly then throw "assignment"
    let v ← if l.length > 1 then copied v else pure v
    let (p, t) := (← fresh, ← fresh)
    match x.code, x.place with
    | .get i, none =>
      if x.via.isSome || x.ty.refers && x.own && !v.own || x.ty.refers && (← get).first == some x.code then throw "assignment"
      pure ([], .set t v.code, [if x.ty.whole then store x.code { v with code := .get t } else .set i (.get t)])
    | c, q =>
      unless q.isSome || x.ty.whole do throw "assignment"
      writeTo x
      pure ([Code.set p (q.getD c)], .set t v.code, [store (.get p) { v with code := .get t }])
  pure (seqs (parts.flatMap (·.1) ++ before :: parts.map (·.2.1) ++ parts.flatMap (·.2.2)))

def X.list : X → List X
  | .cons a r => a :: r.list
  | _ => []

/-- `l := r`, where `l` are the variables that exist. -/
def define (xs : List X) (l r : List E) : R Code := do
  let parts ← (xs.zip (l.zip (values r).1)).mapM fun (x, e, v) => do
    let .new x := x | return (if x = .none then none else some e, [])
    if v.ty = .void || v.static.isSome && v.ty.refers then throw "declaration"
    let i ← declare x v.ty (v.own || v.ty.whole)
    if v.ty.whole ∧ v.ty.unit ≠ 8 then throw "a copy of narrow elements"
    pure (some { code := .get i, ty := v.ty, own := v.own || v.ty.whole }, if v.ty.whole then [Code.set i (.alloca (.num v.ty.bytes))] else [])
  pure (seqs (parts.flatMap (·.2) ++ [← assign (parts.map (·.1)) r]))

def change (o : O) (a v : E) : R Code := do
  match a.code, a.place with
  | .get i, none => pure (.set i (← operate o a v).code)
  | .load n _, some p =>
    writeTo a
    let t ← fresh
    pure (.store n (.set t p) (← operate o { a with code := .load n (.get t) } v).code)
  | _, _ => throw "assignment"

def leave (r : List E) : R Code := do
  let (ts, (vs, before)) := ((← get).results, values r)
  unless vs.length == ts.length do throw "return"
  let vs ← (ts.zip vs).mapM fun (t, v) => as t v
  if before = .unset then discard (beside vs .unset .void)
  if hidden ts then return seqs (before :: vs.zipIdx.map (fun (v, i) => store (.get i) v) ++ [Code.ret .unset])
  match vs with
  | [] => pure (.ret .unset)
  | [a] => if a.ty.refers && some a.code != (← get).first then throw "return" else pure (.ret a.code)
  | a :: b :: _ => pure (.seq before (.ret (.bin .or u128 a.code (.bin .shl u128 b.code (.num 64)))))

/-- The results but the parameter that comes back. -/
def returned (K : Known) (l : X) : R (List E) := do
  let some x := (← get).again | exprs K l
  unless l.list.getLast? == some (.var x) do throw "return"
  exprs K (l.list.dropLast.foldr .cons .nil)

/-- What comes before a loop over `a`, what begins a turn, and what ends it. -/
def ranging (key value : X) (a : E) : R (List Code × List Code × Code) := do
  let (p, n, k) := (← fresh, ← fresh, ← fresh)
  let count := a.ty matches .int ..
  let (m, t) ← if count then (do pure (a.ty, ← integer a)) else pure (int, i64)
  let a ← if value = .none then pure a else copied a
  let start ← if count then pure (Code.set n a.code) else pure (.seq (.set p a.code) (.set n (← length a (.get p))))
  let i ← match key with | .new x => declare x m false | _ => fresh
  let x ← match value with
    | .new x => do
      let e ← copied (← lying (← step { a with code := .get p } { code := .get k, ty := m }) (← element a.ty))
      pure (.set (← declare x e.ty e.ty.whole) e.code)
    | _ => pure .unset
  pure ([start, .set k (.num 0)], [.ite (.bin .lt t (.get k) (.get n)) .unset .brk, .set i (.get k), x], .set k (.bin .add t (.get k) (.num 1)))

mutual
def stmt (K : Known) : X → R Code
  | .block l => do let x ← fresh; pure (.scope x (.num 8) 8 (seqs (← stmts K l)))      -- the objects of a block end with it
  | .run a => do
    let a ← expr K a
    if a.code matches .call .. | .copy .. | .fill .. | .set _ (.call ..) | .seq (.call ..) _ then pure a.code else throw "statement"
  | .brk => pure .brk
  | .cont => pure .cont
  | .none => pure .unset
  | .decl xs t => seqs <$> xs.mapM (zero · t)
  | .ite .none (.truth false) _ b => stmt K b
  | .ite first c a b => do
    let first ← stmt K first
    let c ← as .bool (← expr K c)
    let a ← if c.code = .num 0 then pure .unset else stmt K a
    let b ← stmt K b
    pure (if first = .unset then .ite c.code a b else .seq first (.ite c.code a b))
  | .ret l => do leave (← if l = .nil && (← get).again.isNone then (·.named) <$> get else returned K l)
  | .range key value a body => do
    let (start, turn, last) ← ranging key value (← expr K a)
    pure (seqs (start ++ [.loop (seqs (turn ++ [← stmt K body])) last]))
  | .loop first c last body => do
    let before := (← get).names.length
    let first ← stmt K first
    let names := (← get).names
    if (names.take (names.length - before)).any (·.2.ty.whole) then throw "an object as the variable of a loop"
    let c ← as .bool (← expr K c)
    let last ← stmt K last
    pure (.seq first (.loop (.seq (.ite c.code .unset .brk) (← stmt K body)) last))
  | .change o a b => do let a ← expr K a; change o a (← expr K b)
  | .assign false (.cons (.var x) .nil) (.cons (.num .void 0) .nil) => do
    if (← get).again == some x then modify ({ · with gone := true }); pure .unset else throw "nil"
  | .assign true l r => do let r ← exprs K r; define l.list (← exprs K l) r
  | .assign false l r => do
    if let .cons (.call f .none a) .nil := r then
      if l.list.length > 2 && l.list.all (· matches .var _) && l.list.isSuffixOf a.list && (a.list.take (a.list.length - l.list.length)).all (fun | .lit t .nil => t.bytes ≤ 2 ^ 20 | _ => false) then
        if K.echoes.lookup f == some l.list.length then return .unset
        if (K.sigs.lookup f).isNone then throw ("?" ++ f)
    let a ← exprs K l; assign ((l.list.zip a).map fun x => if x.1 = .none then none else x.2) (← exprs K r)
  | _ => throw "statement"

/-- An array of narrow elements lives from its declaration to the end of the block. -/
def stmts (K : Known) : X → R (List Code)
  | .cons a r => do
    let c ← stmt K a
    let born ← modifyGet fun s => (s.born, { s with born := none })
    let rest ← if c matches .ite .. && leaves c then pure [] else stmts K r
    pure (match born with | some (x, n, al) => [.scope x (.num n) al (seqs (c :: rest))] | none => c :: rest)
  | .nil => pure []
  | _ => throw "list"
end

/-- A function of the package, by its number, for a receiver and for truth values of parameters. -/
structure Copy where
  func : Nat
  static : Option String
  fixed : List (Nat × Nat)

def function (K : Known) (d : Decl) (static : Option String) (fixed : List (Nat × Nat)) : Except String Known := do
  let g ← static.mapM fun g => (K.globals.lookup g).elim (throw ("$" ++ g)) pure
  let whole := g.any fun g => d.receiver.map (·.2) == [.ptr g.ty]      -- else the receiver embeds a pointer to it
  let ps := (if whole then [] else d.receiver) ++ (d.params.zipIdx.filter fun p => (fixed.lookup p.2).isNone).map (·.1)
  let all := d.results.map (·.2)
  if d.body = .none then
    let laid : T → Bool := fun | .ptr p => p.whole && !p.partly | t => t.word      -- as Go lays them out; a truth value comes last
    if all ≠ [] ∨ d.receiver ≠ [] ∨ !ps.all (laid ·.2) ∨ fixed.any (fun i => i.1 + 1 ≠ d.params.length ∨ d.params.getLast?.map (·.2) ≠ some .bool) then throw "assembly"
    return { K with sigs := K.sigs ++ [(key d.name static fixed, ⟨ps.map (·.2), [], true, false⟩)] }
  if let .cons (.ret l) .nil := d.body then
    if all.length > 2 ∧ d.receiver = [] ∧ l.list = (d.params.drop (d.params.length - all.length)).map (.var ·.1) then return { K with echoes := (d.name, all.length) :: K.echoes }
  let (again, results) := back (ps.map (·.2)) all
  if again.any (fun i => ps.length ≤ i || static.isSome && i == 0) then throw "results"
  if hidden results && !results.all (·.unit == 8) || results.any (· matches .slice _ | .void) then throw "results"
  let h := if hidden results then results.length else 0
  let (body, s) ← (do
    d.params.zipIdx.forM fun ((x, t), i) => (fixed.lookup i).forM fun n => do bind x (← as t { code := .num n, ty := .bool })
    let vs ← ps.zipIdx.mapM fun ((x, t), i) => if again == some i then fresh else declare x t t.whole
    match g, d.receiver with
    | some g, [(x, t@(.ptr _))] => bind x (if whole then { g with ty := t } else { code := .get h, ty := t, via := static })
    | some _, _ => throw "receiver"
    | none, _ => pure ()
    let entry ← (ps.zip vs).zipIdx.mapM fun (((_, t), v), i) =>
      if again == some i then pure [] else match t with
      | .int .. | .bool | .slice _ => pure []
      | .ptr p => pure [Code.set v (.narrow (.get v) (.num p.bytes))]
      | _ => if t.whole then do pure [.set v (← copied { code := .get v, ty := t }).code] else throw "parameter"
    let zeros ← if d.named then (d.results.take results.length).mapM fun (x, t) => zero x t else pure []
    modify fun s => { s with named := d.results.filterMap (s.names.lookup ·.1) }
    pure (seqs (entry.flatten ++ zeros ++ [seqs (← stmts K d.body)])) : R Code).run ⟨h, [], results, [], if ps.isEmpty || !results matches [.ptr _] then none else some (.get h), again.bind (ps[·]?.map (·.1)), false, false, none⟩
  let k := key d.name static fixed
  pure { K with sigs := K.sigs ++ [(k, ⟨ps.map (·.2), all, s.writes, s.gone⟩)], funcs := K.funcs ++ [(k, ⟨h + ps.length, s.vars, body⟩)] }

/-! ## Variables of the package -/

/-- A new object of type `t` with these numbers at these places, and zeros elsewhere. -/
def Known.object (K : Known) (t : T) (l : List (Nat × Nat)) : Known × Code :=
  ({ K with data := K.data ++ [(t.unit, (List.range (t.bytes / t.unit)).map fun i => .val t.unit (.int ((l.lookup (i * t.unit)).getD 0)))] }, .glob K.data.length)

/-- The numbers in a literal, with their places.  The fields of `x` itself may be links. -/
def numbers (x : Option String) (t : T) (off : Nat) : X → Known → Except String (List (Nat × Nat) × Known)
  | .cons (.item k a) r, K => do
    let (o, u) ← slot t k
    let (l, K) ← match a, u, x with
      | .num .void 0, .void, some x => pure ([], { K with links := ((x, k), { code := .stop, ty := .ptr .void }) :: K.links })
      | .num _ v, _, _ => do match (← constant u v).code with | .num n => pure ([(off + o, n)], K) | _ => throw "data"
      | .lit (.slice e@(.int ..)) l, .void, some x => do
        let (K, code) := K.object (.array l.list.length e) (← numbers none (.array l.list.length e) 0 l K).1
        pure ([], { K with links := ((x, k), { code, ty := .slice e, fixed := true }) :: K.links })
      | .lit _ l, _, _ => numbers none u (off + o) l K
      | .truth b, .void, some x => pure ([], { K with links := ((x, k), { code := .num b.toNat, ty := .bool }) :: K.links })
      | .addr (.glob g), .void, some x => do
        let some e := K.globals.lookup g | throw ("$" ++ g)
        pure ([], { K with links := ((x, k), { e with ty := .ptr e.ty }) :: K.links })
      | _, _, _ => throw "data"
    let (l', K) ← numbers x t off r K
    pure (l ++ l', K)
  | _, K => pure ([], K)

def global (K : Known) : String × X → Except String Known
  | (x, .lit t l) => do
    unless t.whole ∧ (K.globals.lookup x).isNone do throw "data"
    let (l, K) ← numbers x t 0 l K
    let (K, code) := K.object t l
    pure { K with globals := (x, { code, ty := t, static := x, fixed := true }) :: K.globals }
  | _ => throw "data"

def Package.read (P : Package) (vars : List Nat) (copies : List Copy) : Except String Known := do
  let K ← vars.foldlM (fun K i => P.vars[i]?.elim (throw "variable") (global K)) {}
  copies.foldlM (fun K c => P.funcs[c.func]?.elim (throw "function") (function K · c.static c.fixed)) K

/-- These variables and these functions of the package, or nothing if they are refused. -/
def Package.program (P : Package) (vars : List Nat) (copies : List Copy) : Program :=
  match P.read vars copies with
  | .ok K => ⟨K.funcs, K.data⟩
  | .error _ => ⟨[], []⟩

end NistP.GoSmall.Words
