import TCB.Left
/-!
# A checker for what a function leaves in its local objects (not trusted; proved sound in `Sound`)

It follows two runs that take the same branches and records, for every byte, whether it may differ between them.
-/
namespace PQ.Left
open NistP.Edge

inductive Ref where
  | arg (j : Nat) | glob (g : Nat) | loc (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `high` may differ between the runs; the others do not. `text j` is argument j, a string whose length, `length j`, is the next argument. -/
inductive V where
  | k (n : Nat) | ptr (r : Ref) (off : Option Nat) | fn (f : String) | text (j : Nat) | length (j : Nat) | low | high
  deriving DecidableEq, Repr, Inhabited

/-- Bit i of `high`: byte i may differ. `rest`: so may all bytes from `size` on, in an object that may be larger (`free`).
Bit i of `after`: byte i is equal at the return; bit i of `fixed`: it has been written, and is not written again. -/
structure Obj where
  size : Nat
  high : Nat
  free : Bool := false
  rest : Bool := false
  out : Bool := true
  after : Nat := 0
  fixed : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The `n` bytes at offset `off` hold `v`. -/
structure Fact where
  r : Ref
  off : Nat
  n : Nat
  v : V
  deriving DecidableEq, Repr, Inhabited

structure S where
  vars : List V
  args : List Obj
  locs : List Obj
  facts : List Fact
  deriving Repr, Inhabited

inductive Res where
  | ok (l : List V) | brk | cont | ret (v : V)
  deriving DecidableEq, Repr, Inhabited

abbrev Outs := List (Res × S)
abbrev Step := S → Option Outs

def fail {α : Type} (_ : Nat) : Option α := none

def ones (n : Nat) : Nat := 2 ^ n - 1
def span (o n : Nat) : Nat := ones n <<< o
def without (a b : Nat) : Nat := a ^^^ (a &&& b)
def bits (a o n : Nat) : Nat := (a >>> o) % 2 ^ n
def within (a b : Nat) : Bool := Nat.beq (a &&& b) a

def V.isHigh : V → Bool
  | .high => true
  | _ => false

def S.obj (s : S) : Ref → Option Obj
  | .arg j => s.args[j]?
  | .glob _ => some { size := 0, high := 0, out := false }
  | .loc i => s.locs[i]?

def S.setObj (s : S) (r : Ref) (o : Obj) : S :=
  match r with
  | .arg j => { s with args := s.args.set j o }
  | .glob _ => s
  | .loc i => { s with locs := s.locs.set i o }

def Obj.quiet (o : Obj) : Bool := Nat.beq o.high 0 && !o.rest
/-- Which of the `n` bytes at `off` may differ. -/
def Obj.part (o : Obj) (off n : Nat) : Nat := bif o.rest && Nat.blt o.size (off + n) then ones n else bits o.high off n

/-- Which of the `n` bytes at the pointer may differ. -/
def S.mask (s : S) (p : V) (n : Nat) : Nat :=
  match p with
  | .ptr r off => match s.obj r, off with
    | some o, some k => o.part k n
    | some o, none => bif o.quiet then 0 else ones n
    | none, _ => ones n
  | _ => ones n

/-- No byte of the object differs. -/
def S.calm (s : S) : V → Bool
  | .ptr r _ => (s.obj r).any Obj.quiet
  | _ => false

def Fact.apart (r : Ref) (off n : Nat) (x : Fact) : Bool := !decide (x.r = r) || Nat.ble (x.off + x.n) off || Nat.ble (off + n) x.off

/-- Some of the `n` bytes at `off` are written, after which the bytes `h` among them may differ. -/
def S.write (s : S) (r : Ref) (off n h : Nat) : Option S :=
  match s.obj r with
  | some o => let a := span off n
    bif o.out && Nat.beq (o.fixed &&& a) 0 then
      let b := match r with | .arg _ => o.after &&& a | _ => 0
      some { s.setObj r { o with high := without (without o.high a ||| (h % 2 ^ n) <<< off) b, fixed := o.fixed ||| b } with
        facts := s.facts.filter (Fact.apart r off n) }
    else fail 1
  | none => fail 2

/-- Bytes are written somewhere in the object: the same at the same place, unless `high`. -/
def S.smear (s : S) (r : Ref) (high : Bool) : Option S :=
  match s.obj r with
  | some o => bif o.out && Nat.beq o.fixed 0 then
      some { s.setObj r (bif high then { o with high := ones o.size ||| o.high, rest := o.rest || o.free } else o) with
        facts := s.facts.filter fun x => !decide (x.r = r) }
    else fail 3
  | none => fail 4

/-- After a copy into bytes that are equal at the return, their source is equal as well. -/
def S.back (s : S) (d : Ref) (off : Nat) (f : V) (n : Nat) : S :=
  match f, s.obj d with
  | .ptr r (some k), some o => match s.obj r with
    | some x => bif decide (r = d) then s else s.setObj r { x with high := without x.high (bits o.fixed off n <<< k) }
    | none => s
  | _, _ => s

def find (r : Ref) (off n : Nat) : List Fact → Option V
  | [] => none
  | x :: l => bif Nat.beq x.off off && Nat.beq x.n n && decide (x.r = r) then some x.v else find r off n l

def level (h : Nat) : V := bif Nat.beq h 0 then .low else .high
def either (a b : V) : V := bif a.isHigh || b.isHigh then .high else .low

def load (s : S) (n : Nat) (p : V) : V :=
  match p with
  | .ptr r (some k) => (find r k n s.facts).getD (level (s.mask p n))
  | _ => level (s.mask p n)

/-! ## Routines -/

/-- From the bytes of the inputs that may differ and the known words among them, the bytes of the results that may differ. -/
abbrev Flow := List Nat → List (Option Nat) → Option (List Nat)

structure Row where
  params : List Param
  status : Bool
  flow : Flow

/-- The arguments may fit the parameters. -/
def admits : List Param → List V → Bool
  | [], [] => true
  | .const c :: l, .k n :: r => Nat.beq c n && admits l r
  | .buffer .. :: _, .k _ :: _ | .pointers .. :: _, .k _ :: _ => false
  | _ :: l, _ :: r => admits l r
  | _, _ => false

def V.plus (p : V) (n : Nat) : V :=
  match p with
  | .ptr r (some o) => .ptr r (some (o + n))
  | .text _ | .length _ => .low
  | _ => p

/-- The lists of pointers are equal in both runs. -/
def sameLists (s : S) : List Param → List V → Bool
  | .pointers _ _ _ _ first k _ :: l, p :: r => Nat.beq (s.mask (p.plus first) (8 * k)) 0 && sameLists s l r
  | _ :: l, _ :: r => sameLists s l r
  | _, _ => true

def inputs (s : S) : List Param → List V → List (Nat × Option Nat)
  | .word _ :: l, v :: r => (0, match v with | .k n => some n | _ => none) :: inputs s l r
  | .buffer _ _ i .. :: l, p :: r => i.map (fun x => (s.mask (p.plus x.1) (x.2 - x.1), none)) ++ inputs s l r
  | .pointers _ _ i _ first k x :: l, p :: r => i.map (fun x => (s.mask (p.plus x.1) (x.2 - x.1), none)) ++
    ((List.range k).map (fun j => (bif s.calm (load s 8 (p.plus (first + 8 * j))) then 0 else ones (x.2 - x.1), none)) ++ inputs s l r)
  | _ :: l, _ :: r => inputs s l r
  | _, _ => []

def writeAt (s : S) (p : V) (x : Span) (h : Nat) : Option S :=
  match p with
  | .ptr r (some k) => s.write r (k + x.1) (x.2 - x.1) h
  | .ptr r none => s.smear r (!Nat.beq h 0)
  | _ => fail 5

/-- The spans are written; each takes its mask from `h`, or else is `all`. -/
def writeSpans (p : V) (all : Bool) : List Span → List Nat → S → Option (List Nat × S)
  | [], h, s => some (h, s)
  | x :: l, [], s => (writeAt s p x (bif all then ones (x.2 - x.1) else 0)).bind (writeSpans p all l [])
  | x :: l, a :: h, s => (writeAt s p x a).bind (writeSpans p all l h)

/-- The spans may be written: unless `all`, the same bytes with the same values. -/
def spoil (p : V) (all : Bool) : List Span → S → Option S
  | [], s => some s
  | x :: l, s => (match p with
      | .ptr r none => s.smear r all
      | _ => writeAt s p x (bif all then ones (x.2 - x.1) else s.mask (p.plus x.1) (x.2 - x.1))).bind (spoil p all l)

def clobber (all : Bool) : List Param → List V → S → Option S
  | .buffer _ _ _ _ j _ :: l, p :: r, s => (spoil p all j s).bind (clobber all l r)
  | _ :: l, _ :: r, s => clobber all l r s
  | _, _, s => some s

def results (all : Bool) : List Param → List V → List Nat → S → Option S
  | .buffer _ _ _ o _ _ :: l, p :: r, h, s => (writeSpans p all o h s).bind fun x => results all l r x.1 x.2
  | _ :: l, _ :: r, h, s => results all l r h s
  | _, _, _, s => some s

def Row.run (g : Row) (a : List V) (s : S) : Option (V × S) :=
  let same := !a.any V.isHigh && sameLists s g.params a
  let i := inputs s g.params a
  let all := !(same && (inputs s (g.params.map Param.core) a).all (Nat.beq ·.1 0))
  let h := bif all && same then (g.flow (i.map (·.1)) (i.map (·.2))).getD [] else []
  ((clobber all g.params a s).bind (results all g.params a h)).map (bif all && g.status then .high else .low, ·)

/-! ## Joins -/

def V.join (a b : V) : V :=
  bif decide (a = b) then a else match a, b with
    | .ptr r _, .ptr r' _ => bif decide (r = r') then .ptr r none else .low
    | _, _ => either a b

def Obj.join (a b : Obj) : Obj := { a with high := a.high ||| b.high, rest := a.rest || b.rest, fixed := a.fixed ||| b.fixed }
def Obj.alike (a b : Obj) : Bool := Nat.beq a.size b.size && a.free == b.free && a.out == b.out && Nat.beq a.after b.after &&
  within a.fixed a.after && within b.fixed b.after

def all2 {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: r => f a b && all2 f l r
  | _, _ => false

def S.alike (s t : S) : Bool := Nat.beq s.vars.length t.vars.length && all2 Obj.alike s.args t.args && all2 Obj.alike s.locs t.locs

def S.join (s t : S) : S :=
  ⟨List.zipWith V.join s.vars t.vars, List.zipWith Obj.join s.args t.args, List.zipWith Obj.join s.locs t.locs, s.facts.filter (t.facts.elem ·)⟩

/-- A state that covers the results of all rows that the arguments may fit. -/
def runRows (a : List V) (s : S) : List Row → Option (V × S) → Option Outs
  | [], y => some (y.toList.map fun y => (.ok [y.1], y.2))
  | g :: l, y => bif admits g.params a then (g.run a s).bind fun x => match y with
      | some y => bif x.2.alike y.2 then runRows a s l (some (x.1.join y.1, x.2.join y.2)) else fail 6
      | none => runRows a s l (some x)
    else runRows a s l y

def V.covers (a b : V) : Bool := decide (a.join b = a)
def Obj.covers (a b : Obj) : Bool := a.alike b && within b.high a.high && (a.rest || !b.rest) && within b.fixed a.fixed

/-- `s` says no more than `t`. -/
def S.covers (s t : S) : Bool :=
  all2 V.covers s.vars t.vars && s.facts.all (t.facts.elem ·) && all2 Obj.covers s.args t.args && all2 Obj.covers s.locs t.locs

/-- Values whose join loses no pointer. -/
def V.near (a b : V) : Bool :=
  match a, b with
  | .ptr .., _ | _, .ptr .. | .fn _, _ | _, .fn _ => decide (a = b)
  | _, _ => true

def Res.join : Res → Res → Option Res
  | .ok [a], .ok [b] => bif a.near b then some (.ok [a.join b]) else none
  | .ret a, .ret b => bif a.near b then some (.ret (a.join b)) else none
  | .brk, .brk => some .brk
  | .cont, .cont => some .cont
  | _, _ => none

def add (x : Res × S) : Outs → Outs
  | [] => [x]
  | y :: l => match x.1.join y.1 with
    | some r => bif all2 V.near x.2.vars y.2.vars && decide (x.2.facts = y.2.facts) && x.2.alike y.2 then (r, x.2.join y.2) :: l else y :: add x l
    | none => y :: add x l

def merge : Outs → Outs
  | [] => []
  | x :: l => add x (merge l)

/-! ## Code -/

structure Env where
  data : Nat
  rows : String → List V → Option (List Row)
  /-- The offsets at which numbers are remembered. -/
  keep : List Nat
  /-- The functions at whose calls empty strings are told from others. -/
  readers : List Nat
  /-- After so many states at its head, the states of a loop are joined; after `trips` the check fails. -/
  unroll : Nat
  trips : Nat

def note (E : Env) (r : Ref) (off n : Nat) (v : V) (s : S) : S :=
  match v with
  | .ptr .. => bif Nat.beq n 8 then { s with facts := ⟨r, off, n, v⟩ :: s.facts } else s
  | .k x => bif E.keep.elem off then { s with facts := ⟨r, off, n, .k (x % 256 ^ n)⟩ :: s.facts } else s
  | _ => s

def act (E : Env) (c : Code) (l : List V) (s : S) : Option (Res × S) :=
  let ok (v : V) (s : S) : Res × S := (.ok [v], s)
  match c, l with
  | .unset, [] => some (ok .low s)
  | .num n, [] => some (ok (.k n) s)
  | .fn f, [] => some (ok (.fn f) s)
  | .glob g, [] => bif Nat.blt g E.data then some (ok (.ptr (.glob g) (some 0)) s) else fail 10
  | .get x, [] => (s.vars[x]?).map (ok · s)
  | .brk, [] => some (.brk, s)
  | .cont, [] => some (.cont, s)
  | .ret _, [v] => some (.ret v, s)
  | .set x _, [v] => some (ok v { s with vars := s.vars.set x v })
  | .cast f t _, [a] => some (ok (match a with | .k x => .k (t.pat (f.val x)) | _ => either a a) s)
  | .bin o t _ _, [a, b] => match a, b with
    | .k x, .k y => (o.eval t x y).map fun r => ok (.k r) s
    | _, _ => some (ok (either a b) s)
  | .step size t _ _, [p, i] => some (ok (match p, i with
      | .ptr r (some k), .k n => .ptr r (some (k + size * t.val n).toNat)
      | .ptr r _, i => bif i.isHigh then .high else .ptr r none
      | _, _ => either p i) s)
  | .narrow .., [p, n] => some (ok (bif n.isHigh then .high else match p with | .ptr .. => p | _ => either p p) s)
  | .load n _, [p] => some (ok (load s n p) s)
  | .store n _ _, [p, v] => match p with
    | .ptr r (some k) => (s.write r k n (bif v.isHigh then ones n else 0)).map fun t => ok v (note E r k n v t)
    | .ptr r none => (s.smear r v.isHigh).map (ok v)
    | _ => fail 11
  | .copy .., [d, f, n] => match d, n with
    | .ptr r (some k), .k n => (s.write r k n (s.mask f n)).map fun t => ok d (t.back r k f n)
    | .ptr r _, n => (s.smear r (n.isHigh || !s.calm f)).map (ok d)
    | _, _ => fail 12
  | .fill .., [d, v, n] => match d, n with
    | .ptr r (some k), .k n => (s.write r k n (bif v.isHigh then ones n else 0)).map (ok d)
    | .ptr r _, n => (s.smear r (n.isHigh || v.isHigh)).map (ok d)
    | _, _ => fail 13
  | .apart .., _ => some (ok .low s)
  | _, _ => fail 14

/-- Continues after each result that is not a jump. -/
def andThen (f : List V → Step) : Outs → Option Outs
  | [] => some []
  | (.ok l, s) :: r => (f l s).bind fun a => (andThen f r).map (a ++ ·)
  | x :: r => (andThen f r).map (x :: ·)

def one (f : V → Step) : List V → Step
  | [v], s => f v s
  | _, _ => fail 15

def many : List Step → Step
  | [], s => some [(.ok [], s)]
  | a :: r, s => (a s).bind (andThen (one fun v s => (many r s).bind (andThen fun l s => some [(.ok (v :: l), s)])))

def operate (E : Env) (c : Code) (l : List Step) : Step := fun s => (many l s).bind (andThen fun v s => (act E c v s).map ([·]))

def V.outlive (b : Nat) (v : V) : V :=
  match v with
  | .ptr (.loc i) _ => bif Nat.blt i b then v else .low
  | _ => v

def Res.outlive (b : Nat) : Res → Res
  | .ok l => .ok (l.map (·.outlive b))
  | .ret v => .ret (v.outlive b)
  | r => r

def Fact.older (b : Nat) (x : Fact) : Bool :=
  match x.r with
  | .loc i => Nat.blt i b
  | _ => true

/-- The object number `b` ends. -/
def close (b : Nat) : Outs → Option Outs
  | [] => some []
  | (r, s) :: l => match s.locs[b]? with
    | some o => bif Nat.beq s.locs.length (b + 1) && o.out && !o.free && (o.quiet || Nat.ble o.size 8) then
        (close b l).map ((r.outlive b, { s with vars := s.vars.map (·.outlive b), locs := s.locs.take b, facts := s.facts.filter (Fact.older b) }) :: ·)
      else fail 22
    | none => fail 16

/-- After the body of a loop; `cont` stands for another iteration. -/
def afterBody (next : Step) : Outs → Option Outs
  | [] => some []
  | (.brk, s) :: r => (afterBody next r).map ((.ok [.low], s) :: ·)
  | (.ret v, s) :: r => (afterBody next r).map ((.ret v, s) :: ·)
  | (_, s) :: r => ((next s).bind afterNext).bind fun a => (afterBody next r).map (a ++ ·)
where afterNext : Outs → Option Outs
  | [] => some []
  | (.ok _, s) :: r => (afterNext r).map ((.cont, s) :: ·)
  | (.brk, s) :: r => (afterNext r).map ((.ok [.low], s) :: ·)
  | (.ret v, s) :: r => (afterNext r).map ((.ret v, s) :: ·)
  | (.cont, _) :: _ => fail 17

def again (x : Res × S) : Bool := decide (x.1 = .cont)

/-- A state that covers `s`. Once the loop has been left by `brk`, variables that change are forgotten. -/
def widen (E : Env) (s : S) (seen : List S) (left : Bool) : S :=
  match seen with
  | t :: _ => bif s.alike t then
      bif Nat.blt E.unroll seen.length then s.join t else bif left then { s with vars := List.zipWith V.join s.vars t.vars } else s
    else s
  | [] => s

/-- The states at the head of the loop, and the exits. -/
def iterate (E : Env) (turn : Step) : Nat → List S → List S → Outs → Option (List S × Outs)
  | _, [], seen, exits => some (seen, exits)
  | 0, _, _, _ => fail 18
  | n + 1, s :: todo, seen, exits =>
    bif seen.any (·.covers s) then iterate E turn n todo seen exits else
      let t := widen E s seen (exits.any fun x => match x.1 with | .ok _ => true | _ => false)
      (turn t).bind fun a => iterate E turn n (((merge (a.filter again)).map (·.2)) ++ todo) (t :: seen) (merge (a.filter (!again ·) ++ exits))

abbrev Calls := String → List V → Step

def branch (c : V) (yes no : Step) : Step := fun s =>
  match c with
  | .k n => bif Nat.beq n 0 then no s else yes s
  | .ptr .. | .fn _ => yes s
  | _ => (yes s).bind fun a => (no s).map fun b => merge (a ++ b)

mutual
def exec (E : Env) (call : Calls) (c : Code) : Step :=
  match c with
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .brk | .cont => operate E c []
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a => operate E c [exec E call a]
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b => operate E c [exec E call a, exec E call b]
  | .copy _ a b d | .fill a b d => operate E c [exec E call a, exec E call b, exec E call d]
  | .apart a b d e => operate E c [exec E call a, exec E call b, exec E call d, exec E call e]
  | .seq a b => fun s => (exec E call a s).bind (andThen fun _ => exec E call b)
  | .ite x a b => fun s => (exec E call x s).bind (andThen (one fun v => branch v (exec E call a) (exec E call b)))
  | .scope x n _ body => fun s => (exec E call n s).bind (andThen (one fun v s => match v with
      | .k n => let b := s.locs.length
        (exec E call body ⟨s.vars.set x (.ptr (.loc b) (some 0)), s.args, s.locs ++ [{ size := n, high := 0 }], s.facts.filter (Fact.older b)⟩).bind (close b)
      | _ => fail 19))
  | .loop body next => fun s =>
    (iterate E (fun s => (exec E call body s).bind (afterBody (exec E call next))) E.trips [s] [] []).map (·.2)
  | .call f a => fun s => (exec E call f s).bind (andThen (one fun f s => match f with
      | .fn f => (many (execs E call a) s).bind (andThen (call f))
      | _ => fail 20))
  | .nil | .arg .. | .stop => fun _ => some []

def execs (E : Env) (call : Calls) (c : Code) : List Step :=
  match c with
  | .arg a r => exec E call a :: execs E call r
  | _ => []
end

/-- Back in the caller, whose variables are `vars`. -/
def back (vars : List V) (b : Nat) : Outs → Outs
  | [] => []
  | (.ok _, s) :: l => (.ok [.low], { s with vars }) :: back vars b l
  | (.ret v, s) :: l => (.ok [v.outlive b], { s with vars }) :: back vars b l
  | _ :: l => back vars b l

/-- The pointer to an empty string may point anywhere. -/
def V.split (j : Nat) (empty : Bool) (v : V) : V :=
  match v with
  | .text i => bif Nat.beq i j then (bif empty then .low else .ptr (.arg j) (some 0)) else v
  | .length i => bif Nat.beq i j then (bif empty then .k 0 else .low) else v
  | _ => v

def variants : List V → List V → List (List V)
  | [], a => [a]
  | .text j :: r, a => variants r (a.map (V.split j true)) ++ variants r (a.map (V.split j false))
  | _ :: r, a => variants r a

def each (f : List V → Option Outs) : List (List V) → Option Outs
  | [] => some []
  | a :: r => (f a).bind fun x => (each f r).map (x ++ ·)

/-- Names as numbers, which the kernel compares faster. -/
def key (f : String) : Nat := f.toByteArray.data.toList.foldr (fun c n => 256 * n + c.toNat) 1

/-- Each function calls only later ones. -/
def calls (E : Env) : List (Nat × Func) → Calls
  | [], f, a, s => (E.rows f a).bind fun l => bif l.isEmpty then fail 21 else runRows a s l none
  | (g, F) :: r, f, a, s => bif Nat.beq (key f) g then
      (each (fun a => exec E (calls E r) F.body { s with vars := a ++ List.replicate (F.vars - F.params) .low })
        (bif E.readers.elem g then variants a a else [a])).map fun l => merge (back s.vars s.locs.length l)
    else calls E r f a s

/-! ## A whole function -/

def partMask (j size : Nat) (l : List Part) : Nat :=
  l.foldr (fun a h => bif Nat.beq a.j j then span a.lo (a.hi.getD size - a.lo) ||| h else h) 0

def toEnd (j size : Nat) (l : List Part) : Bool := l.any fun a => Nat.beq a.j j && Nat.ble a.lo size && a.hi.isNone

def object (o : Open) (j n : Nat) (out : Bool) : Obj :=
  ⟨n, without (ones n) (partMask j n o.before), true, !toEnd j n o.before, out, partMask j n o.after, 0⟩

def noObject : Obj := ⟨0, 0, false, false, false, 0, 0⟩

def start (o : Open) : List Param → Nat → List (V × Obj)
  | [], _ => []
  | .buffer 0 1 [(0, 0)] [] [] false :: .word true :: l, j => (.text j, object o j 0 false) :: (.length j, noObject) :: start o l (j + 2)
  | .buffer n _ _ w u _ :: l, j => (.ptr (.arg j) (some 0), object o j n !(w ++ u).isEmpty) :: start o l (j + 1)
  | _ :: l, j => (.low, noObject) :: start o l (j + 1)

def check (E : Env) (fs : List (Nat × Func)) (f : String) (a : List (V × Obj)) : Bool :=
  (calls E fs f (a.map (·.1)) ⟨[], a.map (·.2), [], []⟩).isSome

end PQ.Left
