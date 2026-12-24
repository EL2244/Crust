/-!
# A small imperative language, and what a run of it shows

The hand-written C and Rust around the proved functions is read into this language.  Every conversion, width,
size and offset is written out by the parser, so the meaning is short.  What the source languages leave undefined, and
what panics, has no meaning here: the run is stuck.  So is a run that does something which a language defines and
the reading leaves out.  A statement that a call ends excludes all this; one on the runs
that end (`Quiet`) says nothing of it.  Memory has no bound.
-/
namespace NistP.Edge

/-- An integer type.  A result out of range wraps around, or has no meaning. -/
structure Ty where
  bits : Nat
  signed : Bool
  wraps : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The number that a pattern of bits stands for. -/
def Ty.val (t : Ty) (n : Nat) : Int := if t.signed ∧ 2 ^ t.bits ≤ 2 * n then (n : Int) - 2 ^ t.bits else n
def Ty.pat (t : Ty) (z : Int) : Nat := (z % 2 ^ t.bits).toNat
def Ty.fit (t : Ty) (z : Int) : Option Nat := if t.wraps ∨ t.val (t.pat z) = z then some (t.pat z) else none

/-- Byte `off` of block `blk`, for accesses to the bytes from `lo` up to `hi`: the array or object that the pointer was made for. -/
structure Ptr where
  blk : Nat
  lo : Nat
  hi : Nat
  off : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Val where
  | int (n : Nat)          -- the bits; 0 is also the null pointer
  | ptr (p : Ptr)
  | fn (name : String)
  | unset
  deriving DecidableEq, Repr, Inhabited

inductive Cell where
  | byte (b : UInt8)
  | part (v : Val) (i : Nat)     -- byte i of a stored pointer
  | unset
  deriving DecidableEq, Repr, Inhabited

/-- `addr` is the address of a block that the caller gives; of the others only the alignment is known. -/
structure Block where
  cells : Array Cell
  writable : Bool
  align : Nat
  addr : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Constant data, the caller's blocks, then local objects in the order of their births. -/
abbrev Mem := Array Block

def Block.aligned (b : Block) (off al : Nat) : Bool :=
  match b.addr with
  | some a => (a + off) % al == 0
  | none => b.align % al == 0 && off % al == 0

namespace Mem
def cell (m : Mem) (b o : Nat) : Cell := (m[b]?.bind (·.cells[o]?)).getD .unset
def read (m : Mem) (p : Ptr) (n : Nat) : List Cell := (List.range n).map fun i => m.cell p.blk (p.off + i)
def write (m : Mem) (p : Ptr) (l : List Cell) : Mem :=
  m.modify p.blk fun b => { b with cells := l.zipIdx.foldl (fun c x => c.setIfInBounds (p.off + x.2) x.1) b.cells }

/-- `n` bytes may be read at `p`, which is a multiple of `al`. -/
def ok (m : Mem) (p : Ptr) (n al : Nat) : Bool :=
  m[p.blk]?.any fun b => p.lo ≤ p.off && p.off + n ≤ p.hi && p.hi ≤ b.cells.size && b.aligned p.off al
/-- They may be written. -/
def room (m : Mem) (p : Ptr) (n al : Nat) : Bool := m.ok p n al && m[p.blk]?.any (·.writable)
end Mem

def Ptr.apart (p : Ptr) (n : Nat) (q : Ptr) (k : Nat) : Bool := p.blk != q.blk || p.off + n ≤ q.off || q.off + k ≤ p.off

/-- No pointer to a block from `b` on. -/
def Val.before (b : Nat) : Val → Bool
  | .ptr p => p.blk < b
  | _ => true
def Cell.before (b : Nat) : Cell → Bool
  | .part v _ => v.before b
  | _ => true
/-- A pointer loses its value when its object ends. -/
def Val.outlive (b : Nat) (v : Val) : Val := if v.before b then v else .unset

/-- Least significant byte first. -/
def encode (n : Nat) : Val → Option (List Cell)
  | .int x => some ((List.range n).map fun i => .byte (UInt8.ofNat (x >>> (8 * i))))
  | .unset => none
  | v => if n = 8 then some ((List.range 8).map (.part v)) else none

def number : List Cell → Option Nat
  | [] => some 0
  | .byte b :: r => (number r).map (b.toNat + 256 * ·)
  | _ => none

def decode : List Cell → Option Val
  | l@(.part v _ :: _) => if l = (List.range 8).map (.part v) then some v else none
  | l => (number l).map .int

/-- What an observer sees. -/
inductive Event where
  | turn (b : Bool)                         -- the way a branch goes
  | touch (blk off n : Nat)                 -- a place that is read or written
  | word (n : Nat)                          -- an operand or result on which the time may depend
  | call (f : String) (args : List Val)     -- with the arguments if the function is not of the program
  deriving DecidableEq, Repr, Inhabited

inductive Op where
  | add | sub | mul | div | mod | and | or | xor | shl | shr | lt | le | gt | ge | eq | ne
  | ctz | clz       -- zeros at the low or the high end of the first operand
  deriving DecidableEq, Repr, Inhabited

def Op.eval (o : Op) (t : Ty) (a b : Nat) : Option Nat :=
  match o with
  | .add => t.fit (t.val a + t.val b)
  | .sub => t.fit (t.val a - t.val b)
  | .mul => t.fit (t.val a * t.val b)
  | .div => if b = 0 then none else t.fit ((t.val a).tdiv (t.val b))
  | .mod => if b = 0 then none else (t.fit ((t.val a).tdiv (t.val b))).map fun _ => t.pat ((t.val a).tmod (t.val b))
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shl => if b < t.bits ∧ (t.wraps ∨ 0 ≤ t.val a) then t.fit (t.val a * 2 ^ b) else none
  | .shr => if b < t.bits then some (t.pat (t.val a >>> b)) else none
  | .lt => some (decide (t.val a < t.val b)).toNat
  | .le => some (decide (t.val a ≤ t.val b)).toNat
  | .gt => some (decide (t.val a > t.val b)).toNat
  | .ge => some (decide (t.val a ≥ t.val b)).toNat
  | .eq => some (a == b).toNat
  | .ne => some (a != b).toNat
  | .ctz => (List.range t.bits).find? a.testBit
  | .clz => (List.range t.bits).find? fun i => a.testBit (t.bits - 1 - i)

/-- Both operands of a division, the count of a shift, the outcome of a comparison, the word whose zeros are counted. -/
def Op.shows (o : Op) (a b r : Nat) : List Event :=
  match o with
  | .div | .mod => [.word a, .word b]
  | .shl | .shr => [.word b]
  | .lt | .le | .gt | .ge | .eq | .ne => [.word r]
  | .ctz | .clz => [.word a]
  | _ => []

/-- Expressions and statements in one.  Operands are evaluated from left to right; the parsers refuse text in which
the order matters and the language does not fix it. -/
inductive Code where
  | unset | num (n : Nat) | fn (f : String)
  | glob (g : Nat)                                 -- constant object number g
  | get (x : Nat) | set (x : Nat) (e : Code)
  | bin (o : Op) (t : Ty) (a b : Code)
  | cast (s t : Ty) (a : Code)
  | step (size : Int) (t : Ty) (p i : Code)        -- p + i, for elements of the size and an index of type t; p - i with -size
  | narrow (p n : Code)                            -- p, for the n bytes from there on
  | span (p : Code)                                -- the bytes from p to the end of its object
  | toInt (p : Code) | toPtr (a : Code)
  | load (n : Nat) (p : Code) | store (n : Nat) (p v : Code)
  | probe (n : Nat) (p : Code)                     -- a read whose value is dropped
  | copy (over : Bool) (d s n : Code)              -- over: the two may overlap
  | fill (d v n : Code)
  | apart (p n q k : Code)                         -- a promise of the text
  | alloca (n : Code)                              -- an object that ends with the function
  | scope (x : Nat) (n : Code) (align : Nat) (body : Code)   -- an object of n bytes, x points to it
  | seq (a b : Code) | ite (c a b : Code)
  | loop (body next : Code) | brk | cont | ret (e : Code)
  | call (f args : Code) | nil | arg (a rest : Code)
  | stop
  deriving DecidableEq, Repr, Inhabited

inductive Jump where
  | brk | cont | ret (v : Val)
  deriving DecidableEq, Repr

structure State where
  vars : Array Val
  mem : Mem
  seen : List Event     -- the last one first

abbrev M := ExceptT Jump (StateT State Option)

def act {α : Type} (f : State → Option (α × State)) : M α := fun s => (f s).map fun r => (.ok r.1, r.2)
def stuck {α : Type} : M α := act fun _ => none
def must {α : Type} (o : Option α) : M α := act fun s => o.map (·, s)
def need (c : Mem → Bool) : M Unit := act fun s => if c s.mem then some ((), s) else none
def look {α : Type} (f : Mem → α) : M α := act fun s => some (f s.mem, s)
def see (l : List Event) : M Unit := act fun s => some ((), { s with seen := l.reverse ++ s.seen })
def change (f : Mem → Mem) : M Unit := act fun s => some ((), { s with mem := f s.mem })
def assign (x : Nat) (v : Val) : M Unit :=
  act fun s => if x < s.vars.size then some ((), { s with vars := s.vars.setIfInBounds x v }) else none

def Val.nat : Val → Option Nat
  | .int n => some n
  | _ => none
def Val.place : Val → Option Ptr
  | .ptr p => some p
  | _ => none
def Val.truth : Val → Option Bool
  | .int n => some (n != 0)
  | .unset => none
  | _ => some true

def fetch (p : Ptr) (n al : Nat) : M (List Cell) := do
  need (·.ok p n al); see [.touch p.blk p.off n]; look (·.read p n)
/-- A pointer is not stored in an object that is older than its own. -/
def put (p : Ptr) (l : List Cell) (al : Nat) : M Unit := do
  need fun m => m.room p l.length al && l.all (·.before (p.blk + 1))
  see [.touch p.blk p.off l.length]; change (·.write p l)
def birth (n align : Nat) : M Val := act fun s =>
  some (.ptr ⟨s.mem.size, 0, n, 0⟩, { s with mem := s.mem.push ⟨.replicate n .unset, true, align, none⟩ })

/-- Runs `c`; then the objects from number `b` on end, and the variables are `vars` of what they were. -/
def closing (b : Nat) (vars : Array Val → Array Val) (c : M Val) : M Val := fun s =>
  (c s).map fun r =>
    (match r.1 with
      | .ok v => .ok (v.outlive b)
      | .error (.ret v) => .error (.ret (v.outlive b))
      | e => e,
     { r.2 with vars := vars r.2.vars, mem := r.2.mem.shrink b })

def catching (c : M Val) (h : Jump → Option Val) : M Val := tryCatch c fun j => (h j).elim (throw j) pure

/-- At most so many turns; `brk` ends them. -/
def turns (turn : M Val) : Nat → M Val
  | 0 => stuck
  | n + 1 => do
    let go ← tryCatch (do let _ ← turn; pure true) fun j => if j = .brk then pure false else throw j
    if go then turns turn n else pure .unset

section
variable (call : String → List Val → M Val) (fuel : Nat)

mutual
def eval : Code → M Val
  | .unset => pure .unset
  | .num n => pure (.int n)
  | .fn f => pure (.fn f)
  | .glob g => do let n ← must (← look (·[g]?.map (·.cells.size))); pure (.ptr ⟨g, 0, n, 0⟩)
  | .get x => act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)
  | .set x e => do let v ← eval e; assign x v; pure v
  | .bin o t a b => do
    let a ← must (← eval a).nat
    let b ← must (← eval b).nat
    let r ← must (o.eval t a b)
    see (o.shows a b r); pure (.int r)
  | .cast s t a => do let a ← must (← eval a).nat; pure (.int (t.pat (s.val a)))
  | .step size t p i => do
    let p ← must (← eval p).place
    let o := p.off + size * t.val (← must (← eval i).nat)
    if p.lo ≤ o ∧ o ≤ p.hi then pure (.ptr { p with off := o.toNat }) else stuck
  | .narrow p n => do
    let p ← must (← eval p).place
    let n ← must (← eval n).nat
    if p.lo ≤ p.off ∧ p.off + n ≤ p.hi then pure (.ptr { p with lo := p.off, hi := p.off + n }) else stuck
  | .span p => do let p ← must (← eval p).place; pure (.int (p.hi - p.off))
  | .toInt p => do
    let p ← must (← eval p).place
    let a ← must (← look (·[p.blk]?.bind (·.addr)))
    pure (.int (a + p.off))
  | .toPtr a => do
    let a ← must (← eval a).nat
    let (b, i) ← must (← look (·.zipIdx.find? fun x => x.1.addr.any fun s => s ≤ a && a < s + x.1.cells.size))
    pure (.ptr ⟨i, 0, b.cells.size, a - b.addr.getD 0⟩)
  | .load n p => do let p ← must (← eval p).place; must (decode (← fetch p n n))
  | .store n p v => do
    let p ← must (← eval p).place
    let v ← eval v
    put p (← must (encode n v)) n; pure v
  | .probe n p => do let p ← must (← eval p).place; let _ ← fetch p n n; pure .unset
  | .copy over d s n => do
    let d ← must (← eval d).place
    let s ← must (← eval s).place
    let n ← must (← eval n).nat
    if over || d.apart n s n then do put d (← fetch s n 1) 1; pure (.ptr d) else stuck
  | .fill d v n => do
    let d ← must (← eval d).place
    let v ← must (← eval v).nat
    let n ← must (← eval n).nat
    put d (.replicate n (.byte (UInt8.ofNat v))) 1; pure (.ptr d)
  | .apart p n q k => do
    let p ← must (← eval p).place
    let n ← must (← eval n).nat
    let q ← must (← eval q).place
    let k ← must (← eval k).nat
    if p.apart n q k then pure .unset else stuck
  | .alloca n => do let n ← must (← eval n).nat; see [.word n]; birth n 16
  | .scope x n align body => do
    let n ← must (← eval n).nat
    let b ← look (·.size)
    see [.word n]
    closing b (·.map (·.outlive b)) do assign x (← birth n align); eval body
  | .seq a b => do let _ ← eval a; eval b
  | .ite c a b => do
    let c ← must (← eval c).truth
    see [.turn c]
    if c then eval a else eval b
  | .loop body next =>
    turns (do let _ ← catching (eval body) (fun j => if j = .cont then some .unset else none); eval next) fuel
  | .brk => throw .brk
  | .cont => throw .cont
  | .ret e => do throw (.ret (← eval e))
  | .call f args => do
    let .fn f ← eval f | stuck
    call f (← evals args)
  | .nil | .arg .. | .stop => stuck

def evals : Code → M (List Val)
  | .nil => pure []
  | .arg a r => do
    let v ← eval a
    if v = .unset then stuck else pure (v :: (← evals r))
  | _ => stuck
end
end

structure Func where
  params : Nat
  vars : Nat          -- parameters first
  body : Code
  deriving DecidableEq, Repr, Inhabited

/-- A piece of constant data. -/
inductive Init where
  | val (n : Nat) (v : Val)
  | pad (n : Nat)
  deriving DecidableEq, Repr, Inhabited

def Init.cells : Init → List Cell
  | .val n v => (encode n v).getD []
  | .pad n => .replicate n .unset

structure Program where
  funcs : List (String × Func)
  data : List (Nat × List Init)        -- alignment and contents
  deriving DecidableEq, Repr, Inhabited

/-- What the functions that are not of the program do. -/
abbrev Outside := String → List Val → Mem → Option (Val × Mem)

/-- A call, with a bound on the depth of calls and the turns of each loop. -/
def run (P : Program) (X : Outside) : Nat → String → List Val → M Val
  | 0, _, _ => stuck
  | n + 1, f, args =>
    match P.funcs.lookup f with
    | none => do see [.call f args]; act fun s => (X f args s.mem).map fun r => (r.1, { s with mem := r.2 })
    | some F => do
      see [.call f []]
      need fun _ => args.length == F.params && F.params ≤ F.vars
      let (b, old) ← act fun s => some ((s.mem.size, s.vars),
        { s with vars := args.toArray ++ Array.replicate (F.vars - F.params) .unset })
      closing b (fun _ => old) <| tryCatch (do let _ ← eval (run P X n) n F.body; pure .unset) fun
        | .ret v => pure v
        | _ => stuck

section
open Lean.Order
variable {γ : Type} [PartialOrder γ]

@[partial_fixpoint_monotone] theorem monotone_tryCatch {α : Type} {x : γ → M α} {h : Jump → M α} (hx : monotone x) :
    monotone fun g => tryCatch (x g) h := by
  intro g g' hg s
  have := hx g g' hg s
  show ExceptT.tryCatch (x g) h s ⊑ ExceptT.tryCatch (x g') h s
  simp only [ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind]
  generalize x g s = u, x g' s = v at this
  cases this
  · exact FlatOrder.rel.bot
  · exact PartialOrder.rel_refl

@[partial_fixpoint_monotone] theorem monotone_catching {x : γ → M Val} {h : Jump → Option Val} (hx : monotone x) :
    monotone fun g => catching (x g) h := monotone_tryCatch hx

@[partial_fixpoint_monotone] theorem monotone_closing {x : γ → M Val} {b : Nat} {w : Array Val → Array Val} (hx : monotone x) :
    monotone fun g => closing b w (x g) := by
  intro g g' hg s
  have := hx g g' hg s
  show closing b w (x g) s ⊑ closing b w (x g') s
  simp only [closing]
  generalize x g s = u, x g' s = v at this
  cases this
  · exact FlatOrder.rel.bot
  · exact PartialOrder.rel_refl
end

/-! The meaning of code is the least solution of the equations below: a loop or a call that does not end is stuck. -/
mutual
/-- What a piece of code does. -/
noncomputable def means (P : Program) (X : Outside) : Code → M Val
  | .unset => pure .unset
  | .num n => pure (.int n)
  | .fn f => pure (.fn f)
  | .glob g => do let n ← must (← look (·[g]?.map (·.cells.size))); pure (.ptr ⟨g, 0, n, 0⟩)
  | .get x => act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)
  | .set x e => do let v ← means P X e; assign x v; pure v
  | .bin o t a b => do
    let a ← must (← means P X a).nat
    let b ← must (← means P X b).nat
    let r ← must (o.eval t a b)
    see (o.shows a b r); pure (.int r)
  | .cast s t a => do let a ← must (← means P X a).nat; pure (.int (t.pat (s.val a)))
  | .step size t p i => do
    let p ← must (← means P X p).place
    let o := p.off + size * t.val (← must (← means P X i).nat)
    if p.lo ≤ o ∧ o ≤ p.hi then pure (.ptr { p with off := o.toNat }) else stuck
  | .narrow p n => do
    let p ← must (← means P X p).place
    let n ← must (← means P X n).nat
    if p.lo ≤ p.off ∧ p.off + n ≤ p.hi then pure (.ptr { p with lo := p.off, hi := p.off + n }) else stuck
  | .span p => do let p ← must (← means P X p).place; pure (.int (p.hi - p.off))
  | .toInt p => do
    let p ← must (← means P X p).place
    let a ← must (← look (·[p.blk]?.bind (·.addr)))
    pure (.int (a + p.off))
  | .toPtr a => do
    let a ← must (← means P X a).nat
    let (b, i) ← must (← look (·.zipIdx.find? fun x => x.1.addr.any fun s => s ≤ a && a < s + x.1.cells.size))
    pure (.ptr ⟨i, 0, b.cells.size, a - b.addr.getD 0⟩)
  | .load n p => do let p ← must (← means P X p).place; must (decode (← fetch p n n))
  | .store n p v => do
    let p ← must (← means P X p).place
    let v ← means P X v
    put p (← must (encode n v)) n; pure v
  | .probe n p => do let p ← must (← means P X p).place; let _ ← fetch p n n; pure .unset
  | .copy over d s n => do
    let d ← must (← means P X d).place
    let s ← must (← means P X s).place
    let n ← must (← means P X n).nat
    if over || d.apart n s n then do put d (← fetch s n 1) 1; pure (.ptr d) else stuck
  | .fill d v n => do
    let d ← must (← means P X d).place
    let v ← must (← means P X v).nat
    let n ← must (← means P X n).nat
    put d (.replicate n (.byte (UInt8.ofNat v))) 1; pure (.ptr d)
  | .apart p n q k => do
    let p ← must (← means P X p).place
    let n ← must (← means P X n).nat
    let q ← must (← means P X q).place
    let k ← must (← means P X k).nat
    if p.apart n q k then pure .unset else stuck
  | .alloca n => do let n ← must (← means P X n).nat; see [.word n]; birth n 16
  | .scope x n align body => do
    let n ← must (← means P X n).nat
    let b ← look (·.size)
    see [.word n]
    closing b (·.map (·.outlive b)) do assign x (← birth n align); means P X body
  | .seq a b => do let _ ← means P X a; means P X b
  | .ite c a b => do
    let c ← must (← means P X c).truth
    see [.turn c]
    if c then means P X a else means P X b
  | .loop body next => do
    let go ← tryCatch (do
        let _ ← (do let _ ← catching (means P X body) (fun j => if j = .cont then some .unset else none); means P X next)
        pure true) fun j => if j = .brk then pure false else throw j
    if go then means P X (.loop body next) else pure .unset
  | .brk => throw .brk
  | .cont => throw .cont
  | .ret e => do throw (.ret (← means P X e))
  | .call f args => do
    let .fn f ← means P X f | stuck
    means.call P X f (← means.args P X args)
  | .nil | .arg .. | .stop => stuck
partial_fixpoint

noncomputable def means.args (P : Program) (X : Outside) : Code → M (List Val)
  | .nil => pure []
  | .arg a r => do
    let v ← means P X a
    if v = .unset then stuck else pure (v :: (← means.args P X r))
  | _ => stuck
partial_fixpoint

/-- What a call does. -/
noncomputable def means.call (P : Program) (X : Outside) (f : String) (args : List Val) : M Val :=
  match P.funcs.lookup f with
  | none => do see [.call f args]; act fun s => (X f args s.mem).map fun r => (r.1, { s with mem := r.2 })
  | some F => do
    see [.call f []]
    need fun _ => args.length == F.params && F.params ≤ F.vars
    let (b, old) ← act fun s => some ((s.mem.size, s.vars),
      { s with vars := args.toArray ++ Array.replicate (F.vars - F.params) .unset })
    closing b (fun _ => old) <| tryCatch (do let _ ← means P X F.body; pure .unset) fun
      | .ret v => pure v
      | _ => stuck
partial_fixpoint
end

/-- The constant data is in place. -/
def Program.Loaded (P : Program) (m : Mem) : Prop :=
  ∀ (g : Nat) d, P.data[g]? = some d → m[g]? = some ⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩

/-- The call of `f` in the memory `m` ends with the value `v` in the memory `m'`, and shows `seen`. -/
def Runs (P : Program) (X : Outside) (f : String) (args : List Val) (m : Mem) (v : Val) (m' : Mem) (seen : List Event) : Prop :=
  means.call P X f args ⟨#[], m, []⟩ = some (.ok v, State.mk #[] m' seen)

end NistP.Edge
