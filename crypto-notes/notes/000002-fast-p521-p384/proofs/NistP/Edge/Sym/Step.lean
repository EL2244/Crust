import NistP.Edge.Sym.Path
/-!
# The executor in small steps

For evaluation in pieces.  Not trusted: `StepSound.lean` proves that it follows `whole`.  It does not read `E.path`: at a test of
data it waits for `choose`, unless `L` tests have been made, so that paths share the steps of their common beginning.
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

inductive R where
  | v (x : V) | l (x : List V) | o (x : Out)

inductive Ctl where
  | ev (c : Code) | st (c : Code) | as (c : Code) | give (r : R)

/-- A state without its builder. -/
structure Kept where
  fault : SV
  nz : List SV
  vars : Trie V
  nvars : Nat
  objs : Trie Obj
  top : Nat
  tests : List SV

def S.kept (s : S) : Kept := ⟨s.fault, s.nz, s.vars, s.nvars, s.objs, s.top, s.tests⟩
def Kept.on (k : Kept) (b : Bld) (fresh : Nat) : S := ⟨b, k.fault, k.nz, k.vars, k.nvars, k.objs, k.top, fresh, k.tests⟩

/-- What is left to do with a result. -/
inductive Fr where
  | ops (c : Code) (todo : List Code) (done : List V)
  | seqE (b : Code) | iteE (a b : Code) | callF (args : Code) | callA (f : String) | argL (r : Code) | argR (v : V)
  | scopeE (x align : Nat) (body : Code) | scopeS (x align : Nat) (body : Code) | pop (t : Nat) | loopE
  | ret | drop | both (b : Code) | iteS (a b : Code) | loopB (body next : Code) | loopN (body next : Code)
  | back (old : Trie V × Nat × Nat) (args : List V) (rules : List (Rule × List Num))
  | first (c : SV) (b : Ctl) (k : Kept) | second (c : SV) (x : R) (k : Kept) (nz : List SV)

structure Conf where
  ctl : Ctl
  todo : List Fr
  s : S

section
variable (E : Env)

def doStep (size : Int) (t : Ty) (p i : V) : SM V := do need (alive E · p); faulty fun _ => step size t p i
def doNarrow (p k : V) : SM V := do need (alive E · p); some? (narrow p k)
def doSpan (p : V) : SM V := do need (alive E · p); some? (span p)
def doLoad (k : Nat) (p : V) : SM V :=
  match rawLoad E k p with
  | some v => pure v
  | none => do
    match ← peek (partLoad E · k p) with
    | some x => lift fun _ => x
    | none => do let p ← faulty (settle E · (.k k) p); lift (load E · k p)
def doStore (k : Nat) (p v : V) : SM V := do let p ← faulty (settle E · (.k k) p); commit E (store E k p v); pure v
def doProbe (k : Nat) : V → SM V
  | .ptr r lo hi off _ => do
    let o ← some? (← peek (objOf E · r))
    check ((Nat.beq k 1 || Nat.beq k o.ew && Nat.beq (off % o.ew) 0) && Nat.ble lo off && Nat.ble (off + k) hi && Nat.ble hi o.len); pure .void
  | .row r lo hi x a c _ mov => do
    let o ← some? (← peek (objOf E · r))
    let _ ← some? (rows o lo hi x a c o.ew mov)
    check (Nat.beq k 1); pure .void
  | _ => fail
def doCopy (over : Bool) (d s k : V) : SM V := do let s ← faulty (settle E · k s); commit E (copy E over d s k); pure d
def doFill (d v k : V) : SM V := do commit E (fill E d v k); pure d
def doApart (p a q b : V) : SM V := do need (apart E · p a q b); pure .void
def doAlloca : V → SM V
  | .k k => birth k 16
  | _ => fail

def operands : Code → List Code
  | .set _ a | .cast _ _ a | .span a | .load _ a | .probe _ a | .alloca a => [a]
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b => [a, b]
  | .copy _ a b c | .fill a b c => [a, b, c]
  | .apart a b c d => [a, b, c, d]
  | _ => []

/-- The values of the operands are given last first. -/
def apply : Code → List V → SM V
  | .set x _, [v] => do setVar x v; pure v
  | .bin o t _ _, [y, x] => lift (bin ·.nz o t x y)
  | .cast s t _, [x] => lift fun _ => cast s t x
  | .step size t _ _, [i, p] => doStep E size t p i
  | .narrow .., [k, p] => doNarrow E p k
  | .span _, [p] => doSpan E p
  | .load k _, [p] => doLoad E k p
  | .store k _ _, [v, p] => doStore E k p v
  | .probe k _, [p] => doProbe E k p
  | .copy over .., [k, s, d] => doCopy E over d s k
  | .fill .., [k, v, d] => doFill E d v k
  | .apart .., [b, q, a, p] => doApart E p a q b
  | .alloca _, [k] => doAlloca k
  | _, _ => fail

def joinR (c : SV) : R → R → BM R
  | .v x, .v y => do pure (.v (← mergeE c x y))
  | .o x, .o y => do pure (.o (← joinOut c x y))
  | _, _ => fail

def rejoin (c : SV) (x : R) (k : Kept) (nz : List SV) (z : R) : SM R := fun n => do
  let (r, b1) ← joinR c x z n.b
  let (m, b2) ← merge c (k.on n.b 0) n b1
  pure (r, { n with b := b2, vars := m.1, objs := m.2.1, fault := m.2.2, nz })

def opened (x align k : Nat) : SM Nat := do let t ← peek (·.top); setVar x (← birth k align); pure t

def backTo (old : Trie V × Nat × Nat) (args : List V) (rules : List (Rule × List Num)) (r : Out) : SM V := do
  leave old
  match r with
  | .ret v => applyRules E args v rules
  | .next live => do check (live == cst 1); applyRules E args .void rules

/-! ### Calls by summary on words that are nodes or constants -/

def atomOf : SV → Option Atom
  | .c w => some (.c w)
  | .n i => some (.n i)
  | _ => none

def repeatA (a : Atom) : Nat → List Atom → List Atom
  | 0, l => l
  | n + 1, l => repeatA a n (a :: l)

/-- The nodes below `top`, n of them, before l. -/
def nodesA : Nat → Nat → List Atom → List Atom
  | 0, _, l => l
  | n + 1, top, l => nodesA n (Nat.pred top) (.n (Nat.pred top) :: l)

def Cells.atoms : Cells → (lo hi : Nat) → List Atom → Option (List Atom)
  | .nil, lo, hi, l => bif Nat.blt lo hi then none else some l
  | .same a, lo, hi, l => match atomOf a.v with | some x => some (repeatA x (Nat.sub hi lo) l) | none => none
  | .run u d _, lo, hi, l => bif Nat.ble d (Nat.add lo u) && Nat.ble lo hi then some (nodesA (Nat.sub hi lo) (Nat.sub (Nat.add hi u) d) l) else none
  | .split p a b, lo, hi, l =>
    bif Nat.ble hi p then a.atoms lo hi l else bif Nat.ble p lo then b.atoms lo hi l else
      match b.atoms p hi l with
      | some l => a.atoms lo p l
      | none => none

def fitAtoms (s : S) (objs : List Shape) : List Param → List V → Option (List Atom)
  | [], [] => some []
  | .word :: ps, .k n :: vs => bif Nat.ble n top then (fitAtoms s objs ps vs).map (.c (BitVec.ofNat 64 n) :: ·) else none
  | .word :: ps, .w a :: vs => do let x ← atomOf a.v; (fitAtoms s objs ps vs).map (x :: ·)
  | .num n :: ps, .k n' :: vs => bif Nat.beq n n' then fitAtoms s objs ps vs else none
  | .arr i reads writes :: ps, .ptr r lo hi off _ :: vs => do
    let h ← objs[i]?
    let o ← objOf E s r
    let l ← fitAtoms s objs ps vs
    bif spans o lo hi off h.len && Nat.beq o.ew h.ew && (!h.out || o.out) && (!writes || h.out) then
      bif reads then o.cells.atoms (off / o.ew) (off / o.ew + width h) l else some l
    else none
  | _, _ => none

def laid (c : Cells) (i m most : Nat) : Nat → Cells
  | 0 => c
  | n + 1 => c.flush i ⟨.n m, most, top⟩ (n + 1)

/-- `backs` for the nodes from m on -/
def backsFrom (objs : List Shape) : List Param → List V → Nat → SM Unit
  | .arr i _ true :: ps, .ptr (.obj j st) lo hi off _ :: vs, m => do
    let h := objs.getD i default
    let o ← some? (← peek (objOf E · (.obj j st)))
    check (spans o lo hi off h.len && Nat.beq o.ew h.ew && o.out)
    wrote E j o (laid o.cells (off / o.ew) m (256 ^ o.ew - 1) (width h))
    backsFrom objs ps vs (m + width h)
  | .arr _ _ true :: _, _, _ => fail
  | _ :: ps, _ :: vs, m => backsFrom objs ps vs m
  | _, _, _ => pure ()

def atomSV : Atom → SV
  | .c w => .c w
  | .n i => .n i

def bySumA (u : Sum) (args : List V) : SM V := fun s =>
  match fitAtoms E s u.objs u.params args with
  | none => bySum E u args s
  | some l => (do
    need (pairsOk E · u (u.params.zip args))
    callFault u.fault (l.map atomSV)
    let n := nOut u.objs u.params
    let m ← lift fun _ b => some (b.node (.app u.id l (n + u.ret.toNat)))
    backsFrom E u.objs u.params args m
    pure (bif u.ret then mk (.n (m + n)) top else .void) : SM V) s

def bySumsA (args : List V) : List Sum → SM V
  | [] => fail
  | u :: r => fun s =>
    match bySumA E u args s with
    | some x => some x
    | none => bySumsA args r s

def given {α : Type} (f : α → R) (K : List Fr) (x : Option (α × S)) : Option Conf :=
  match x with
  | some y => some ⟨.give (f y.1), K, y.2⟩
  | none => none

/-- What a call of f leads to; turns: how long loops may be if the call is made at once (a choice). -/
inductive Target where
  | sums (l : List Sum) | body (F : Func) (rules : List Rule) (turns : Nat) | none

def Target.allow (n : Nat) : Target → Target
  | .body F r _ => .body F r n
  | t => t

def target (f : String) : Target :=
  bif E.sums.any (·.name == f) then .sums (E.sums.filter (·.name == f)) else
    match E.funcs.lookup f with
    | some F => .body F (E.rules.filter (·.name == f)) 0
    | none => .none

/-- A number by which a name is found -/
def nameKey (f : String) : Nat := Nat.mod (f.toByteArray.data.toList.foldl (fun h c => Nat.add (Nat.mul h 131) c.toNat) 0) 4093

def targetIn (t : Trie (List (String × Target))) (f : String) : Target :=
  match t.get (nameKey f) with
  | some l => (l.lookup f).getD .none
  | none => .none

def entering (f : String) (F : Func) (rules : List Rule) (args : List V) : SM (List (Rule × List Num) × Trie V × Nat × Nat) := do
  let rules ← prepare E f args rules
  let old ← enter F args
  pure (rules, old)

def calling (tg : String → Target) (f : String) (args : List V) (K : List Fr) (s : S) : Option Conf :=
  match tg f with
  | .sums l => given .v K (bySumsA E args l s)
  | .body F rules _ =>
    match entering E f F rules args s with
    | some (y, t) => some ⟨.st F.body, .back y.2 args y.1 :: K, t⟩
    | none => none
  | .none => none

/-- Both ways, the first with the frames `more`. -/
def split (c : SV) (a : Ctl) (more : List Fr) (b : Ctl) (K : List Fr) (s : S) : Conf :=
  ⟨a, more ++ .first c b s.kept :: K, { s with nz := c :: s.nz }⟩

/-! ## Code as functions

What depends on the code alone is done outside of the functions, so that the kernel does it once. -/

abbrev Then (α : Type) := α → S → Option Conf
abbrev Run (α : Type) := S → Then α → Option Conf
abbrev Into := List Fr → S → Option Conf

def thru {α : Type} (x : SM α) : Run α := fun s k =>
  match x s with
  | some y => k y.1 y.2
  | none => none

def orElse (x : Option Conf) (y : Unit → Option Conf) : Option Conf :=
  match x with
  | some c => some c
  | none => y ()

structure Fun (α β : Type) where
  run : α → β

def getter : Nat → Nat → Fun (Trie V) (Option V)
  | 0, _ => ⟨fun _ => none⟩
  | n + 1, k =>
    bif Nat.beq k 1 then ⟨fun | .nil => none | .node v _ _ => v⟩ else
      let g := getter n (Nat.shiftRight k 1)
      bif Nat.beq (Nat.land k 1) 0 then ⟨fun | .nil => none | .node _ l _ => g.run l⟩ else ⟨fun | .nil => none | .node _ _ r => g.run r⟩

def setter : Nat → Nat → Fun V (Trie V → Trie V)
  | 0, k => ⟨fun x t => t.setR (some x) k⟩
  | n + 1, k =>
    bif Nat.beq k 1 then ⟨fun x => fun | .nil => .node (some x) .nil .nil | .node _ l r => .node (some x) l r⟩ else
      let g := setter n (Nat.shiftRight k 1)
      bif Nat.beq (Nat.land k 1) 0 then ⟨fun x => fun | .nil => Trie.nil.setR (some x) k | .node v l r => .node v (g.run x l) r⟩
      else ⟨fun x => fun | .nil => Trie.nil.setR (some x) k | .node v l r => .node v l (g.run x r)⟩

/-- The numbers below this stand for themselves. -/
def room (t : Ty) : Nat := bif t.signed then Nat.div (Nat.pow 2 t.bits) 2 else Nat.pow 2 t.bits

def opOf (o : Edge.Op) (t : Ty) : Fun Nat (Nat → Option Nat) :=
  let m := room t
  let both (f : Nat → Nat → Nat) : Fun Nat (Nat → Option Nat) := ⟨fun a b => bif Nat.blt a m then bif Nat.blt b m then some (f a b) else o.eval t a b else o.eval t a b⟩
  match o with
  | .add => ⟨fun a b => bif Nat.blt (Nat.add a b) m then some (Nat.add a b) else o.eval t a b⟩
  | .sub => ⟨fun a b => bif Nat.ble b a && Nat.blt a m then some (Nat.sub a b) else o.eval t a b⟩
  | .mul => ⟨fun a b => bif Nat.blt (Nat.mul (Nat.succ a) (Nat.succ b)) m then some (Nat.mul a b) else o.eval t a b⟩
  | .div => ⟨fun a b => bif Nat.blt 0 b && Nat.blt (Nat.add a b) m then some (Nat.div a b) else o.eval t a b⟩
  | .mod => ⟨fun a b => bif Nat.blt 0 b && Nat.blt (Nat.add a b) m then some (Nat.mod a b) else o.eval t a b⟩
  | .shr => ⟨fun a b => bif Nat.blt b t.bits && Nat.blt a m then some (Nat.shiftRight a b) else o.eval t a b⟩
  | .shl => ⟨fun a b => bif Nat.blt b t.bits then bif Nat.blt (Nat.shiftLeft a b) m then some (Nat.shiftLeft a b) else o.eval t a b else none⟩
  | .and => ⟨fun a b => some (Nat.land a b)⟩
  | .or => ⟨fun a b => some (Nat.lor a b)⟩
  | .xor => ⟨fun a b => some (Nat.xor a b)⟩
  | .lt => both fun a b => bif Nat.blt a b then 1 else 0
  | .le => both fun a b => bif Nat.ble a b then 1 else 0
  | .gt => both fun a b => bif Nat.blt b a then 1 else 0
  | .ge => both fun a b => bif Nat.ble b a then 1 else 0
  | .eq => ⟨fun a b => some (bif Nat.beq a b then 1 else 0)⟩
  | .ne => ⟨fun a b => some (bif Nat.beq a b then 0 else 1)⟩
  | o => ⟨o.eval t⟩

/-- objOf -/
def living (s : S) (r : Ref) (k : Obj → Option Conf) : Option Conf :=
  match r with
  | .glob g => match E.globs.get g with | some o => k o | none => none
  | .obj j st =>
    match s.objs.get j with
    | some o => bif Nat.blt j s.top then bif Nat.beq o.stamp st then k o else none else none
    | none => none

def getK (x : Option V) : Run V := fun s k =>
  match x with
  | some (.k n) => k (.k n) s
  | some (.w a) => k (.w a) s
  | some (.ptr r lo hi off ex) => living E s r fun _ => k (.ptr r lo hi off ex) s
  | some v => thru (do let v ← some? (near E s v); need (alive E · v); pure v) s k
  | none => none

def setK (x : Nat) (g : V → Trie V → Trie V) (v : V) : Run V := fun s k =>
  bif Nat.blt x s.nvars then k v { s with vars := g v s.vars } else none

def binK (f : Nat → Nat → Option Nat) (o : Edge.Op) (t : Ty) (x y : V) : Run V := fun s k =>
  match x, y with
  | .k a, .k b => match f a b with | some r => k (.k r) s | none => none
  | x, y => thru (lift (bin ·.nz o t x y)) s k

def castK (m : Nat) (a t : Ty) (x : V) : Run V := fun s k =>
  match x with
  | .k n => bif Nat.blt n m then k (.k n) s else k (.k (t.pat (a.val n))) s
  | x => thru (lift fun _ => cast a t x) s k

def stepK (e m : Nat) (t : Ty) (p i : V) : Run V := fun s k =>
  match p, i with
  | .ptr r lo hi off ex, .k n =>
    bif Nat.blt n m then
      bif Nat.ble lo (Nat.add off (Nat.mul e n)) then bif Nat.ble (Nat.add off (Nat.mul e n)) hi then
        living E s r fun _ => k (.ptr r lo hi (Nat.add off (Nat.mul e n)) ex) s else none else none
    else thru (doStep E (.ofNat e) t p i) s k
  | p, i => thru (doStep E (.ofNat e) t p i) s k

def wordK (r : Ref) (lo hi off : Nat) (ex : Bool) : Run V := fun s k =>
  living E s r fun o =>
    bif Nat.beq o.ew 8 then
      bif Nat.beq (Nat.mod off 8) 0 then bif Nat.ble lo off then bif Nat.ble (Nat.add off 8) hi then bif Nat.ble hi o.len then
        match o.cells.get (Nat.div off 8) with
        | some a => k (ofNum a) s
        | none => none
      else none else none else none else none
    else thru (doLoad E 8 (.ptr r lo hi off ex)) s k

def loadK (p : V) : Run V := fun s k =>
  match p with
  | .ptr (.obj j st) lo hi off ex => wordK E (.obj j st) lo hi off ex s k
  | .ptr (.glob g) lo hi off ex => bif (E.raw.get g).isSome then thru (doLoad E 8 p) s k else wordK E (.glob g) lo hi off ex s k
  | p => thru (doLoad E 8 p) s k

/-- Half of a constant word -/
def halfK (p : V) : Run V := fun s k =>
  match p with
  | .ptr (.obj j st) lo hi off _ =>
    living E s (.obj j st) fun o =>
      bif Nat.beq o.ew 8 && Nat.beq (Nat.mod off 4) 0 && Nat.ble lo off && Nat.ble (Nat.add off 4) hi && Nat.ble hi o.len then
        match o.cells.get (Nat.div off 8) with
        | some ⟨.c w, _, _⟩ => k (.k (Nat.land (Nat.shiftRight w.toNat (Nat.mul 8 (Nat.mod off 8))) 4294967295)) s
        | _ => thru (doLoad E 4 p) s k
      else thru (doLoad E 4 p) s k
  | p => thru (doLoad E 4 p) s k

def narrowK (p n : V) : Run V := fun s k =>
  match p, n with
  | .ptr r lo hi off _, .k n => bif Nat.ble lo off then bif Nat.ble (Nat.add off n) hi then living E s r fun _ => k (.ptr r off (Nat.add off n) off true) s else none else none
  | p, n => thru (doNarrow E p n) s k

def putK (n j st lo hi off : Nat) (a : Num) (v : V) : Run V := fun s k =>
  living E s (.obj j st) fun o =>
    bif Nat.blt a.most (Nat.pow 256 n) then bif Nat.beq n o.ew then bif Nat.beq (Nat.mod off n) 0 then bif Nat.ble lo off then bif Nat.ble (Nat.add off n) hi then
      bif Nat.ble hi o.len then bif o.out then
        bif E.over then thru (wrote E j o (o.cells.set (Nat.div off n) a)) s fun _ t => k v t
        else k v { s with objs := s.objs.set j { o with cells := o.cells.set (Nat.div off n) a } }
      else none else none else none else none else none else none else none

def storeK (n : Nat) (p v : V) : Run V := fun s k =>
  match p, v with
  | .ptr (.obj j st) lo hi off _, .k x => bif Nat.ble x top then putK E n j st lo hi off ⟨cst x, x, x⟩ v s k else none
  | .ptr (.obj j st) lo hi off _, .w a => putK E n j st lo hi off a v s k
  | p, v => thru (doStore E n p v) s k

/-- The way of a test that is decided. -/
def knownK (x : V) (s : S) (yes no other : Unit → Option Conf) : Option Conf :=
  match x with
  | .k n => bif Nat.beq n 0 then no () else yes ()
  | x =>
    match condAt E x s with
    | some (.inl true, _) => yes ()
    | some (.inl false, _) => no ()
    | _ => other ()

def onTo (k : Then Out) (go : S → Option Conf) (other : Then Out) : Then Out := fun r t =>
  match r with
  | .ret _ => k r t
  | .next (.c v) => bif v == 0 then k r t else go t
  | r => other r t

/-- v, l, o: as an expression, a list of arguments, a statement, at once (possible only if ok); e, m: the beginning of an expression or statement, for the frames;
pre, mpre: as the first of two statements. -/
structure Box where
  ok : Bool
  v : Run V
  l : Run (List V)
  o : Run Out
  pre : Run Out → Run Out
  e : Into
  m : Into
  mpre : Code → Into → Into

def never {α : Type} : Run α := fun _ _ => none
def giving {α : Type} (f : α → R) (K : List Fr) : Then α := fun x t => some ⟨.give (f x), K, t⟩
def plainPre (o : Run Out) : Run Out → Run Out := fun b s k => o s (onTo k (b · k) fun _ _ => none)
def plainM (ok : Bool) (o : Run Out) (m : Into) : Code → Into → Into :=
  bif ok then fun b mb K s => orElse (o s (onTo (giving .o K) (fun t => orElse (mb K t) fun _ => some ⟨.st b, K, t⟩) (giving .o (.both b :: K)))) fun _ => m (.both b :: K) s
  else fun b _ K s => m (.both b :: K) s
def tried {α : Type} (ok : Bool) (f : α → R) (x : Run α) (slow : Into) : Into := bif ok then fun K s => orElse (x s (giving f K)) fun _ => slow K s else slow

/-- A statement -/
def ofStmt (ok : Bool) (v : Run V) (o : Run Out) (e m : Into) : Box := ⟨ok, v, never, o, plainPre o, e, m, plainM ok o m⟩
/-- An expression -/
def ofExpr (ok : Bool) (v : Run V) (slow : Into) : Box :=
  let o : Run Out := fun s k => v s fun _ t => k (.next (cst 1)) t
  ofStmt ok v o (tried ok .v v slow) (tried ok .o o fun K => slow (.drop :: K))
def ofOps (c : Code) (ok : Bool) (v : Run V) (a : Box) : Box := ofExpr ok v fun K => a.e (.ops c (operands c).tail [] :: K)
def one (c : Code) (a : Box) (f : V → Run V) : Box := ofOps c a.ok (fun s k => a.v s fun x t => f x t k) a
def two (c : Code) (a b : Box) (f : V → V → Run V) : Box := ofOps c (a.ok && b.ok) (fun s k => a.v s fun x t => b.v t fun y u => f x y u k) a
def three (c : Code) (a b d : Box) (f : V → V → V → SM V) : Box :=
  ofOps c (a.ok && b.ok && d.ok) (fun s k => a.v s fun x t => b.v t fun y u => d.v u fun z w => thru (f x y z) w k) a
def withNum (c : Code) (a : Box) (n : Nat) (f : V → V → Run V) : Box := one c a fun x => f x (.k n)
def leafOf (v : Run V) : Box := ofExpr true v fun _ _ => none

def iteInto (c : Box) (f : Fr) (a b : Into) (ca cb : Ctl) : Into :=
  bif c.ok then fun K s => orElse (c.v s fun x t => knownK E x t (fun _ => orElse (a K t) fun _ => some ⟨ca, K, t⟩) (fun _ => orElse (b K t) fun _ => some ⟨cb, K, t⟩)
    fun _ => some ⟨.give (.v x), f :: K, t⟩) fun _ => c.e (f :: K) s
  else fun K => c.e (f :: K)

def inScope {α : Type} (x al : Nat) (n : Box) (body : Run α) : Run α := fun s k => n.v s fun z t =>
  match z with
  | .k z => thru (opened x al z) t fun h u => body u fun r w => thru (pop h) w fun _ y => k r y
  | _ => none

def argK (v : V) (s : S) (k : Unit → Option Conf) : Option Conf :=
  match v with
  | .k _ => k ()
  | .ptr r .. => living E s r fun _ => k ()
  | v => bif alive E s v then k () else none

def varsOf : List V → Trie V
  | [a] => .node (some a) .nil .nil
  | [a, b] => .node (some a) (.node (some b) .nil .nil) .nil
  | [a, b, c] => .node (some a) (.node (some b) .nil .nil) (.node (some c) .nil .nil)
  | [a, b, c, d] => .node (some a) (.node (some b) (.node (some d) .nil .nil) .nil) (.node (some c) .nil .nil)
  | l => Trie.ofList l

/-- A call of a function without rules -/
def plainCall (F : Func) (body : Run Out) (args : List V) : Run V := fun s k =>
  bif Nat.beq args.length F.params then
    body { s with vars := varsOf args, nvars := F.vars } fun r t =>
      bif Nat.ble s.top t.top then
        match r with
        | .ret v => k v { t with vars := s.vars, nvars := s.nvars, top := s.top }
        | .next live => bif live == cst 1 then k .void { t with vars := s.vars, nvars := s.nvars, top := s.top } else none
      else none
  else none

def turnsK (body : Run Out) (next : Run V) : Nat → Run Out
  | 0 => never
  | n + 1 => fun s k => body s fun r t =>
    match r with
    | .ret _ => k r t
    | .next (.c v) => bif v == 0 then k (.next (cst 1)) t else next t fun _ u => turnsK body next n u k
    | _ => none

def isUnset : Code → Bool
  | .unset => true
  | _ => false

variable (tg : String → Target) (inl : String → Option (List V → Run V)) (most : Nat)

def comp : Code → Box
  | .unset => leafOf fun s k => k .void s
  | .num n => leafOf fun s k => k (.k n) s
  | .fn f => leafOf fun s k => k (.fn f) s
  | .glob g =>
    match E.globs.get g with
    | some o => leafOf fun s k => k (.ptr (.glob g) 0 o.len 0 true) s
    | none => leafOf never
  | .get x => let g := getter (Nat.succ x) (Nat.succ x); leafOf fun s k => getK E (g.run s.vars) s k
  | c@(.set x a) => let g := setter (Nat.succ x) (Nat.succ x); one c (comp a) (setK x g.run)
  | c@(.bin o t a b) =>
    let f := opOf o t
    match b, comp b with
    | .num n, _ =>
      match a, comp a with
      | .num m, _ => match f.run m n with | some r => leafOf fun s k => k (.k r) s | none => leafOf never
      | _, x => withNum c x n (binK f.run o t)
    | _, y => two c (comp a) y (binK f.run o t)
  | c@(.cast s t a) => one c (comp a) (castK (min (room s) (Nat.pow 2 t.bits)) s t)
  | c@(.step size t p i) =>
    bif E.wins.isEmpty && E.tabs.isEmpty then
      match size with
      | .ofNat e =>
        match i, comp i with
        | .num n, _ => withNum c (comp p) n (stepK E e (room t) t)
        | _, y => two c (comp p) y (stepK E e (room t) t)
      | size => two c (comp p) (comp i) fun p i => thru (doStep E size t p i)
    else leafOf never
  | c@(.narrow p k) => two c (comp p) (comp k) (narrowK E)
  | c@(.span p) => one c (comp p) fun p => thru (doSpan E p)
  | c@(.load k p) => bif Nat.beq k 8 then one c (comp p) (loadK E) else bif Nat.beq k 4 then one c (comp p) (halfK E) else one c (comp p) fun p => thru (doLoad E k p)
  | c@(.store k p v) => two c (comp p) (comp v) (storeK E k)
  | c@(.probe k p) => one c (comp p) fun p => thru (doProbe E k p)
  | c@(.copy over d s k) => three c (comp d) (comp s) (comp k) (doCopy E over)
  | c@(.fill d v k) => three c (comp d) (comp v) (comp k) (doFill E)
  | c@(.apart p a q b) =>
    let (p, a, q, b) := (comp p, comp a, comp q, comp b)
    ofOps c (p.ok && a.ok && q.ok && b.ok) (fun s k => p.v s fun x t => a.v t fun y u => q.v u fun z w => b.v w fun h r => thru (doApart E x y z h) r k) p
  | c@(.alloca k) => one c (comp k) fun k => thru (doAlloca k)
  | .seq a b =>
    let (x, y) := (comp a, comp b)
    let v : Run V := fun s k => x.v s fun _ t => y.v t k
    let z := ofStmt (x.ok && y.ok) v (x.pre y.o) (tried (x.ok && y.ok) .v v fun K => x.e (.seqE b :: K)) (x.mpre b y.m)
    bif breaks (.seq a b) then { z with pre := fun r => x.pre (y.pre r), mpre := fun r mr => x.mpre (.seq b r) (y.mpre r mr) } else z
  | .ite c a b =>
    let (w, x, y) := (comp c, comp a, comp b)
    let ok := w.ok && x.ok && y.ok
    let z := ofStmt ok (fun s k => w.v s fun q t => knownK E q t (fun _ => x.v t k) (fun _ => y.v t k) fun _ => none)
      (fun s k => w.v s fun q t => knownK E q t (fun _ => x.o t k) (fun _ => y.o t k) fun _ => none)
      (iteInto E w (.iteE a b) x.e y.e (.ev a) (.ev b)) (iteInto E w (.iteS a b) x.m y.m (.st a) (.st b))
    bif isUnset b && returns a then
      { z with pre := fun r s k => w.v s fun q t => knownK E q t (fun _ => x.pre r t k) (fun _ => r t k) fun _ => none
               mpre := fun r mr => iteInto E w (.iteS (.seq a r) r) (x.mpre r mr) mr (.st (.seq a r)) (.st r) }
    else z
  | .call c args =>
    let y := comp args
    match c, comp c with
    | .fn f, _ =>
      let slow : Into := bif y.ok then fun K s => orElse (y.l s fun l t => calling E tg f l K t) fun _ => some ⟨.as args, .callA f :: K, s⟩
        else fun K s => some ⟨.as args, .callA f :: K, s⟩
      match inl f with
      | some g => ofExpr y.ok (fun s k => y.l s fun l t => g l t k) slow
      | none => ofExpr false never slow
    | _, x => ofExpr false never fun K => x.e (.callF args :: K)
  | .scope x n al body =>
    let (w, y) := (comp n, comp body)
    ofStmt (w.ok && y.ok) (inScope x al w y.v) (inScope x al w y.o) (fun K => w.e (.scopeE x al body :: K)) fun K => w.e (.scopeS x al body :: K)
  | c@(.loop body next) =>
    let y := comp body
    let z := comp next
    ofStmt (Nat.blt 0 most && y.ok && z.ok) never (bif E.turns.isEmpty then turnsK y.o z.v most else never) (fun K s => some ⟨.st c, .loopE :: K, s⟩) (bif E.turns.isEmpty then fun K => y.m (.loopB body next :: K) else fun _ _ => none)
  | .brk => ofStmt true never (fun s k => k (.next (cst 0)) s) (fun _ _ => none) fun K s => some ⟨.give (.o (.next (cst 0))), K, s⟩
  | .ret a =>
    let x := comp a
    let o : Run Out := fun s k => x.v s fun v t => k (.ret v) t
    ofStmt x.ok never o (fun _ _ => none) (tried x.ok .o o fun K => x.e (.ret :: K))
  | .nil => { leafOf never with l := fun s k => k [] s }
  | .arg a r =>
    let (x, y) := (comp a, comp r)
    { leafOf never with ok := x.ok && y.ok, l := fun s k => x.v s fun v t => argK E v t fun _ => y.l t fun l u => k (v :: l) u }
  | _ => leafOf never
end

section
variable (E : Env)

variable (tg : String → Target)

def bySummary (f : String) : Option (List V → Run V) :=
  match tg f with
  | .sums l => some fun args => thru (bySumsA E args l)
  | _ => none

def byBody (bx : Nat → Code → Box) (f : String) : Option (List V → Run V) :=
  match tg f with
  | .sums l => some fun args => thru (bySumsA E args l)
  | .body F rules turns =>
    let x := bx turns F.body
    bif x.ok then bif rules.isEmpty && Nat.ble F.params F.vars then some (plainCall F x.o) else some fun args s k => thru (entering E f F rules args) s fun y t => x.o t fun r u => thru (backTo E y.2 args y.1 r) u k else none
  | .none => none

/-- Calls that are made at once: by a summary, or of functions without loops, to this depth. -/
def atOnce : Nat → String → Option (List V → Run V)
  | 0 => bySummary E tg
  | d + 1 => byBody E tg (comp E tg (atOnce d))

def box : Code → Box := comp E tg (atOnce E tg 6) 0

variable (bx : Code → Box) (L : Nat)

def testing (x : V) (a b : Ctl) (K : List Fr) (s : S) : Option Conf :=
  match condAt E x s with
  | some (.inl c, _) => some ⟨bif c then a else b, K, s⟩
  | some (.inr (v, neg), _) => bif Nat.ble L s.tests.length then some (bif neg then split v b [] a K s else split v a [] b K s) else none
  | none => none

def resume (r : R) (todo : List Fr) (s : S) : Option Conf :=
  match todo with
  | [] => none
  | f :: K =>
    match f, r with
    | .both b, .o (.next (.c v)) => bif v == 0 then some ⟨.give r, K, s⟩ else (bx b).m K s
    | .both b, .o (.next live) => some (split live (.st b) [] (.give (.o (.next (cst 0)))) K s)
    | .both _, .o (.ret _) | .loopB .., .o (.ret _) => some ⟨.give r, K, s⟩
    | .loopB body next, .o (.next (.c v)) =>
      bif v == 0 then some ⟨.give (.o (.next (cst 1))), K, s⟩ else
        orElse ((bx next).v s fun _ t => orElse ((bx body).m todo t) fun _ => some ⟨.st body, todo, t⟩) fun _ => some ⟨.ev next, .loopN body next :: K, s⟩
    | .loopB body next, .o (.next live) => some (split live (.ev next) [.loopN body next] (.give (.o (.next (cst 1)))) K s)
    | .loopN body next, .v _ => some ⟨.st body, .loopB body next :: K, s⟩
    | .ops c [] done, .v x => given .v K (apply E c (x :: done) s)
    | .ops c (a :: l) done, .v x => (bx a).e (.ops c l (x :: done) :: K) s
    | .seqE b, .v _ => (bx b).e K s
    | .iteE a b, .v x => testing E L x (.ev a) (.ev b) K s
    | .iteS a b, .v x => testing E L x (.st a) (.st b) K s
    | .callF args, .v (.fn f) => orElse ((bx args).l s fun l t => calling E tg f l K t) fun _ => some ⟨.as args, .callA f :: K, s⟩
    | .callA f, .l l => calling E tg f l K s
    | .argL a, .v x => bif alive E s x then some ⟨.as a, .argR x :: K, s⟩ else none
    | .argR x, .l l => some ⟨.give (.l (x :: l)), K, s⟩
    | .scopeE x al body, .v (.k k) => (opened x al k s).map fun y => ⟨.ev body, .pop y.1 :: K, y.2⟩
    | .scopeS x al body, .v (.k k) => (opened x al k s).map fun y => ⟨.st body, .pop y.1 :: K, y.2⟩
    | .pop t, r => given (fun _ => r) K (pop t s)
    | .loopE, .o (.next live) => bif live == cst 1 then some ⟨.give (.v .void), K, s⟩ else none
    | .ret, .v x => some ⟨.give (.o (.ret x)), K, s⟩
    | .drop, .v _ => some ⟨.give (.o (.next (cst 1))), K, s⟩
    | .back old args rules, .o o => given .v K (backTo E old args rules o s)
    | .first c b k, r => some ⟨b, .second c r s.kept k.nz :: K, k.on s.b s.fresh⟩
    | .second c x k nz, r => given id K (rejoin c x k nz r s)
    | _, _ => none

def moveBy (c : Conf) : Option Conf :=
  match c.ctl with
  | .st x => (bx x).m c.todo c.s
  | .ev x => (bx x).e c.todo c.s
  | .give r => resume E tg bx L r c.todo c.s
  | .as .nil => some ⟨.give (.l []), c.todo, c.s⟩
  | .as (.arg a r) => orElse ((bx (.arg a r)).l c.s (giving .l c.todo)) fun _ => (bx a).e (.argL r :: c.todo) c.s
  | .as _ => none

def move : Nat → Conf → Option Conf := moveBy E tg (box E tg)

/-- Test number i is taken to find a word other than 0, or 0. -/
def choose (i : Nat) (nz : Bool) (c : Conf) : Option Conf :=
  match c.ctl, c.todo with
  | .give (.v x), f :: K =>
    match (match f with | .iteE a b => some (Ctl.ev a, Ctl.ev b) | .iteS a b => some (.st a, .st b) | _ => none), condAt E x c.s with
    | some (a, b), some (.inr (v, neg), _) =>
      bif Nat.beq c.s.tests.length i then (assume v nz c.s).map fun y => ⟨bif nz != neg then a else b, K, y.2⟩ else none
    | _, _ => none
  | _, _ => none

/-- The beginning of `whole`: the inputs, and the call. -/
def opening (u : Sum) : Option (List SV × Conf) :=
  let o := startObjs u.params u.objs 0 0
  let a := startArgs u.objs u.params o.2
  bif shaped u && !E.sums.any (·.name == u.name) && Nat.beq E.nArg u.objs.length && E.over == u.over then
    match lift (fitArgs E · u.objs u.params a.1) ⟨Bld.init a.2, cst 0, [], .nil, 0, o.1, u.objs.length, 1, []⟩ with
    | some (ins, s) => some (ins, ⟨.give (.l a.1), [.callA u.name], s⟩)
    | none => none
  else none

def lastly (u : Sum) (v : V) : SM (List SV) := do
  let a := startArgs u.objs u.params (startObjs u.params u.objs 0 0).2
  need (Nat.beq ·.top u.objs.length)
  let w := written u.params a.1
  let outs ← lift (fitArgs E · u.objs w.1 w.2)
  bif u.ret then do let r ← lift fun _ => num v; pure (outs ++ [r.v])
  else do check (v == .void); pure outs

/-- Its end: the results. -/
def closing (u : Sum) (c : Conf) : Option (List SV × S) :=
  match c.ctl, c.todo with
  | .give (.v v), [] => lastly E u v c.s
  | _, _ => none
end

end NistP.Edge.Sym
