import NistP.Arith.Net
import NistP.Arith.SlpEquiv
import NistP.Scalar.Comb
import NistP.Models.Link.Rule
/-!
# From a sequence of field-level steps to a schedule of group operations

A scalar multiplication is given as a list of steps on field elements (`Net.FStep`).  The checker follows the
steps, keeps a list of facts ("these elements represent this point", "this element holds these bits of the
scalar") and applies proved rules (`Spec`) to them.  Points are integer combinations of the registers of a
schedule (`Sched.Schedule`), which the checker writes as it goes: a table lookup, a name for a sum, or a list of
combinations that a rule requires to be non-zero.  If the rules are right, the steps and the initial facts hold and
that schedule is safe, all facts hold.

Steps with the same number belong to one *stage*.  A script gives, for each step, *plans*: lists of *acts*, such as
learning the equations of the stage's program or using a rule.  A rule about a program can be used *virtually*: its
lines are evaluated on polynomials, and its products are matched with those that the steps compute, by linear
elimination and by lists of factors.  A product that is new gets a name, a *ghost*.  Element `i` of the steps is the
indeterminate `K i`; ghosts take the numbers in between, so fewer than `K` can be made between two elements.

This is proof by reflection.  Equations are decided by rewriting with known relations, a special case of the ideal
membership test by which CoqCryptoLine (ePrint 2022/1116) decides algebraic specifications.
This file needs no library beyond Lean's core; soundness is in `NistP.Models.Link.Sound`.
-/
namespace NistP.Link
open Isa.Sym NistP.FPoly
open NistP.Sched

structure Cfg where
  /-- the modulus of the field and the order of the group -/
  m : Nat
  n : Nat
  rules : List Rule
  /-- stages that run a program -/
  progs : List (Nat × Slp) := []
  /-- statements that hold of finite points only -/
  fin : List Nat := []
  tables : List Table := [⟨1, []⟩]
  /-- give sums of points a register -/
  name : Bool := true
  deriving Repr, Inhabited

/-! ## Polynomials modulo known relations

Element `i` of the steps is the indeterminate `K i`; the others are ghosts, introduced in ascending order. -/

def K : Nat := 65536

structure Alg where
  /-- ghosts below `N` may be in use -/
  N : Nat
  /-- monomial = polynomial of smaller monomials -/
  rels : Trie (List (Mon × Terms))
  /-- indeterminate = polynomial -/
  defs : Trie Terms
  /-- polynomial = product -/
  prods : Trie (List (Terms × Terms × Terms))
  /-- polynomial = number times the product of a list of factors -/
  facs : Trie (List (Terms × Nat × List (Nat × Terms))) := .empty
  /-- product of a list of factors = polynomial -/
  byFac : Trie (List (List (Nat × Terms) × Terms)) := .empty
  /-- operand, result and other operand of multiplications (for the search only) -/
  ops : Trie (List (Terms × Terms × Terms)) := .empty
  /-- sample values that agree with the definitions (to give up early only) -/
  smp : Trie Nat := .empty
  deriving Inhabited

def key : Mon → Nat
  | [] => 0
  | x :: a => (key a * 1000003 + x / 65536 * 1021 + x % 65536 + 1) % 4194301

def monEq : Mon → Mon → Bool
  | [], [] => true
  | x :: a, y :: b => Nat.beq x y && monEq a b
  | _, _ => false

def termsEq : Terms → Terms → Bool
  | [], [] => true
  | (a, c) :: p, (b, d) :: q => Nat.beq c d && monEq a b && termsEq p q
  | _, _ => false

def lookMon (a : Mon) : List (Mon × Terms) → Option Terms
  | [] => none
  | (b, r) :: l => bif monEq a b then some r else lookMon a l

def Alg.find (s : Alg) (a : Mon) : Option Terms :=
  match s.rels.get (key a) with
  | none => none
  | some l => lookMon a l

/-- Each variable of a monomial with the product of the others. -/
def splits : Mon → List (Nat × Mon)
  | [] => []
  | x :: a => (x, a) :: (splits a).map fun e => (e.1, x :: e.2)

def Alg.findOne (m : Nat) (s : Alg) (pre : Mon) : List (Nat × Mon) → Option Terms
  | [] => none
  | (x, a) :: l =>
    match s.find (monIns x pre) with
    | some r => some (mulTerm m a 1 r)
    | none => s.findOne m pre l

def Alg.findTwo (m : Nat) (s : Alg) : List (Nat × Mon) → Option Terms
  | [] => none
  | (x, a) :: l =>
    match s.findOne m [x] (splits a) with
    | some r => some r
    | none => s.findTwo m l

/-- A smaller polynomial that equals the monomial. -/
def Alg.redMon (m : Nat) (s : Alg) : Mon → Option Terms
  | [] => none
  | [x] => s.find [x]
  | x :: y :: a =>
    match s.findOne m [] (splits (x :: y :: a)) with
    | some r => some r
    | none =>
      match s.find (x :: y :: a) with
      | some r => some r
      | none => bif a.isEmpty then none else s.findTwo m (splits (x :: y :: a))

def Alg.pass (m : Nat) (s : Alg) : Terms → Terms × Bool
  | [] => ([], false)
  | (a, c) :: p =>
    match s.pass m p, s.redMon m a with
    | (q, _), some r => (add m (mulTerm m [] c r) q, true)
    | (q, false), none => ((a, c) :: q, false)
    | (q, true), none => (add m [(a, c)] q, true)

def Alg.reduceF (m : Nat) (s : Alg) : Nat → Terms → Terms
  | 0, p => p
  | f + 1, p =>
    match s.pass m p with
    | (q, true) => s.reduceF m f q
    | (q, false) => q

def Alg.reduce (m : Nat) (s : Alg) (p : Terms) : Terms := s.reduceF m 64 p

def egcd : Nat → Int → Int → Int → Int → Int
  | 0, _, _, u, _ => u
  | f + 1, a, b, u, w => if b = 0 then u else egcd f b (a % b) w (u - a / b * w)

/-- The inverse modulo `m` (no proof rests on it). -/
def inv (m c : Nat) : Nat := bif Nat.beq c 1 then 1 else (egcd 1200 c m 1 0 % m).toNat

def lead : Terms → Mon × Nat
  | [] => ([], 0)
  | [t] => t
  | _ :: p => lead p

def monic (m : Nat) (p : Terms) : Terms := mulTerm m [] (inv m (lead p).2) p

def sub (m : Nat) (p q : Terms) : Terms := add m p (neg m q)

/-- Learn that `p = 0`. -/
def Alg.addRel (m : Nat) (s : Alg) (p : Terms) : Alg :=
  let q := monic m (s.reduce m p)
  match (lead q).1 with
  | [] => s
  | x :: a =>
    { s with rels := s.rels.set (key (x :: a)) ((x :: a, sub m [(x :: a, 1)] q) :: (s.rels.get (key (x :: a))).getD []) }

/-- Learn that `r = a b`. -/
def Alg.addProd (m : Nat) (s : Alg) (r a b : Terms) : Alg :=
  let i := inv m (lead r).2
  let k := key (lead r).1
  { s with prods := s.prods.set k ((mulTerm m [] i r, mulTerm m [] i a, b) :: (s.prods.get k).getD []) }

def isConst : Terms → Bool
  | [] => true
  | [([], _)] => true
  | _ => false

def hashP : Terms → Nat
  | [] => 0
  | (a, c) :: p => (hashP p * 31 + key a * 7 + c % 1000003) % 4194301

/-- Factors, each with a number by which they are sorted. -/
abbrev Facs := List (Nat × Terms)

def mergeHead (a : Nat × Terms) (l : Facs) (rest : Facs → Facs) : Facs → Facs
  | [] => a :: l
  | b :: r => bif Nat.ble a.1 b.1 then a :: rest (b :: r) else b :: mergeHead a l rest r

def merge : Facs → Facs → Facs
  | [], r => r
  | a :: l, r => mergeHead a l (merge l) r

def termsEq' : Facs → Facs → Bool
  | [], [] => true
  | a :: l, b :: r => Nat.beq a.1 b.1 && termsEq a.2 b.2 && termsEq' l r
  | _, _ => false

def hashF (l : Facs) : Nat := l.foldl (fun h e => (h + e.1 * e.1 + 1) % 4194301) 0

def lookFac (p : Terms) : List (Terms × Nat × Facs) → Option (Nat × Facs)
  | [] => none
  | (q, r) :: l => bif termsEq p q then some r else lookFac p l

def Alg.facOf1 (m : Nat) (s : Alg) (x : Terms) : Nat × Facs :=
  let c := (lead x).2
  bif isConst x then (c, []) else
  bif Nat.beq (c * inv m c % m) 1 then
    match lookFac (monic m x) ((s.facs.get (hashP (monic m x))).getD []) with
    | some r => (c * r.1 % m, r.2)
    | none => (c, [(hashP (monic m x), monic m x)])
  else (1, [(0, x)])

def Alg.facMon (m : Nat) (s : Alg) (c : Nat) : Mon → Nat × Facs
  | [] => (c, [])
  | v :: a => ((s.facOf1 m [([v], 1)]).1 * (facMon m s c a).1 % m, merge (s.facOf1 m [([v], 1)]).2 (facMon m s c a).2)

/-- The polynomial as a number times a product of factors. -/
def Alg.facOf (m : Nat) (s : Alg) : Terms → Nat × Facs
  | [(x :: y :: a, c)] => s.facMon m c (x :: y :: a)
  | p => s.facOf1 m p

def lookProd (p : Facs) : List (Facs × Terms) → Option Terms
  | [] => none
  | (q, r) :: l => bif termsEq' p q then some r else lookProd p l

/-- A polynomial that is known to be the product of the factors. -/
def Alg.prodOf (s : Alg) (l : Facs) : Option Terms := lookProd l ((s.byFac.get (hashF l)).getD [])

/-- Learn that `r` is `c` times the product of the factors. -/
def Alg.addFac (m : Nat) (s : Alg) (r : Terms) (c : Nat) (l : Facs) : Alg :=
  bif Nat.beq (c * inv m c % m) 1 && Nat.ble l.length 1024 && !isConst r then
    { s with
      facs := s.facs.set (hashP (monic m r))
        ((monic m r, inv m (lead r).2 * c % m, l) :: (s.facs.get (hashP (monic m r))).getD [])
      byFac := s.byFac.set (hashF l) ((l, mulTerm m [] (inv m c) r) :: (s.byFac.get (hashF l)).getD []) }
  else s

def Alg.addOp (m : Nat) (s : Alg) (r x y : Terms) : Alg :=
  let k := hashP (monic m x)
  { s with ops := s.ops.set k ((monic m x, r, mulTerm m [] (lead x).2 y) :: (s.ops.get k).getD []) }

/-- Learn that `r = x y`. -/
def Alg.note (m : Nat) (s : Alg) (r x y : Terms) : Alg := ((s.addProd m r x y).addOp m r x y).addOp m r y x

def Alg.sample (m : Nat) (s : Alg) (p : Terms) : Nat :=
  p.foldl (fun acc t => (acc + t.1.foldl (fun a v => a * (s.smp.get v).getD ((v + 77777) ^ 13 % m) % m) t.2) % m) 0

def monOk (N : Nat) : Mon → Bool
  | [] => true
  | x :: a => (Nat.blt x N || Nat.beq (x % K) 0) && monOk N a

/-- No ghost from `N` on occurs. -/
def ok (N : Nat) : Terms → Bool
  | [] => true
  | (a, _) :: p => monOk N a && ok N p

/-- The product, as a linear form: what is not known of it becomes a new ghost. -/
def Alg.mulCut (m : Nat) (s : Alg) (x y : Terms) : Option (Alg × Terms) :=
  bif isConst x || isConst y then some (s, mul m x y) else
  let q := s.reduce m (mul m x y)
  let c := (s.facOf m x).1 * (s.facOf m y).1 % m
  let l := merge (s.facOf m x).2 (s.facOf m y).2
  match s.prodOf l with
  | some r => some ((s.addRel m (sub m q (mulTerm m [] c r))).note m (mulTerm m [] c r) x y, s.reduce m (mulTerm m [] c r))
  | none =>
    bif linear q then some ((s.note m q x y).addFac m q c l, q) else
    bif !Nat.beq (s.N % K) 0 && ok s.N q then
      let g : Terms := [([s.N], 1)]
      some (((Alg.addRel m { s with N := s.N + 1, defs := s.defs.set s.N q, smp := s.smp.set s.N (s.sample m q) } (sub m q g)).note m g x y).addFac m g c l, g)
    else none

def Alg.evalE (m : Nat) (env : List Terms) : Expr → Alg → Option (Alg × Terms)
  | .var i, s => some (s, env.getD i [])
  | .const c, s => some (s, const m c)
  | .add a b, s => (evalE m env a s).bind fun x => (evalE m env b x.1).bind fun y => some (y.1, add m x.2 y.2)
  | .sub a b, s => (evalE m env a s).bind fun x => (evalE m env b x.1).bind fun y => some (y.1, sub m x.2 y.2)
  | .neg a, s => (evalE m env a s).bind fun x => some (x.1, neg m x.2)
  | .smul c a, s => (evalE m env a s).bind fun x => some (x.1, mul m (const m c) x.2)
  | .mul a b, s => (evalE m env a s).bind fun x => (evalE m env b x.1).bind fun y => y.1.mulCut m x.2 y.2
  | .sq a, s => (evalE m env a s).bind fun x => x.1.mulCut m x.2 x.2

def Alg.evalLines (m : Nat) : List Expr → List Terms → Alg → Option (Alg × List Terms)
  | [], env, s => some (s, env)
  | e :: es, env, s => (evalE m env e s).bind fun x => evalLines m es (env ++ [x.2]) x.1

def Alg.evalSlp (m : Nat) (p : Slp) (a : List Terms) (s : Alg) : Option (Alg × List Terms) :=
  (evalLines m p.lines a s).bind fun x => some (x.1, p.outs.map fun i => x.2.getD i [])

def maxDefMon (d : Trie Terms) : Mon → Nat → Nat
  | [], b => b
  | x :: a, b => maxDefMon d a (bif Nat.ble b x && (d.get x).isSome then x + 1 else b)

/-- One more than the greatest indeterminate that has a definition. -/
def maxDef (d : Trie Terms) : Terms → Nat → Nat
  | [], b => b
  | (a, _) :: p, b => maxDef d p (maxDefMon d a b)

def substMon1 (m x : Nat) (q : Terms) (c : Nat) : Mon → Terms
  | [] => [([], c)]
  | v :: a => bif Nat.beq v x then mul m q (substMon1 m x q c a) else mulTerm m [v] 1 (substMon1 m x q c a)

def subst1 (m x : Nat) (q : Terms) : Terms → Terms
  | [] => []
  | (a, c) :: p => add m (substMon1 m x q c a) (subst1 m x q p)

/-- Zero after unfolding definitions, the latest first. -/
def zeroX (m : Nat) (d : Trie Terms) : Nat → Terms → Bool
  | _, [] => true
  | 0, _ => false
  | f + 1, t :: p =>
    Nat.ble p.length 300 &&
    match maxDef d (t :: p) 0 with
    | 0 => false
    | x + 1 =>
      match d.get x with
      | some q => zeroX m d f (subst1 m x q (t :: p))
      | none => false

def facEq (a b : Nat × Facs) : Bool := Nat.beq a.1 b.1 && termsEq' a.2 b.2

def Alg.same (m : Nat) (s : Alg) (p q : Terms) : Bool :=
  termsEq p q || (s.reduce m (sub m p q)).isEmpty || facEq (s.facOf m p) (s.facOf m q) ||
    (Nat.beq (s.sample m (s.reduce m (sub m p q))) 0 && zeroX m s.defs 48 (s.reduce m (sub m p q)))

def Alg.sames (m : Nat) (s : Alg) : List Terms → List Terms → Bool
  | [], [] => true
  | p :: l, q :: r => s.same m p q && s.sames m l r
  | _, _ => false

def listEq : List Terms → List Terms → Bool
  | [], [] => true
  | p :: l, q :: r => termsEq p q && listEq l r
  | _, _ => false

/-! ## Combinations of points -/

def ins (c : Int) (i : Nat) : PLin → PLin
  | [] => [(c, i)]
  | (d, j) :: l =>
    bif Nat.blt i j then (c, i) :: (d, j) :: l else
    bif Nat.beq i j then (c + d, j) :: l else (d, j) :: ins c i l

def sorted : PLin → PLin
  | [] => []
  | (c, i) :: l => ins c i (sorted l)

def norm (l : PLin) : PLin := (sorted l).filter fun e => e.1 != 0

def scale (c : Int) (l : PLin) : PLin := l.map fun e => (c * e.1, e.2)

def substL (pts : List PLin) : PLin → PLin
  | [] => []
  | (c, j) :: l => scale c (pts.getD j []) ++ substL pts l

def content : PLin → Int
  | [] => 1
  | [(c, _)] => c
  | (c, _) :: l => let g := content l; g.sign * Int.gcd c g

/-- `l = g l'` with `l'` primitive. -/
def prim (l : PLin) : Int × PLin :=
  let g := content l
  let l' := l.map fun e => (e.1 / g, e.2)
  if scale g l' = l then (g, l') else (1, l)

def selNot : Sel → Sel
  | .bit p => .nbit p
  | .nbit p => .bit p
  | .one => .zero
  | .zero => .one

def selSubst (abs : Bool) (env : List Sel) (s : Sel) : Sel :=
  bif abs then s else
  match s with
  | .bit j => env.getD j .zero
  | .nbit j => selNot (env.getD j .zero)
  | s => s

/-! ## The state -/

structure Known where
  bits : List Sel
  pt : PLin
  args : List Terms
  deriving Repr, Inhabited

structure St where
  alg : Alg
  facts : Trie (List Known)
  /-- the schedule so far, the newest step first; it defines register `len - 1` -/
  steps : List Step
  len : Nat
  looks : List (Look × Nat)
  /-- steps to which no plan applied -/
  log : List Nat := []
  deriving Inhabited

def St.bucket (s : St) (r : Nat) : List Known := (s.facts.get r).getD []

def St.push (s : St) (r : Nat) (f : Known) : St := { s with facts := s.facts.set r (f :: s.bucket r) }

def St.emit (s : St) (st : Step) : St := { s with steps := st :: s.steps, len := s.len + 1 }

def findName (l : PLin) : List Step → Nat → Option Nat
  | [], _ => none
  | .lin o [] :: r, n => if o = l then some (n - 1) else findName l r (n - 1)
  | _ :: r, n => findName l r (n - 1)

/-- The combination, by its register if it has one. -/
def St.fold (s : St) (l : PLin) : PLin :=
  match norm l with
  | a :: b :: r =>
    match findName (prim (a :: b :: r)).2 s.steps s.len with
    | some i => [((prim (a :: b :: r)).1, i)]
    | none => a :: b :: r
  | l => l

def St.name (c : Cfg) (s : St) (l : PLin) : St × PLin :=
  match s.fold l with
  | a :: b :: r =>
    bif c.name then (s.emit (.lin (prim (a :: b :: r)).2 []), [((prim (a :: b :: r)).1, s.len)]) else (s, a :: b :: r)
  | l => (s, l)

def nzProd (nz : Terms → Bool) (q : Terms) : List (Terms × Terms × Terms) → Bool
  | [] => false
  | (r, a, b) :: l => (termsEq r q && nz a && nz b) || nzProd nz q l

def St.isNz (m : Nat) (s : St) : Nat → Terms → Bool
  | 0, _ => false
  | f + 1, p =>
    match monic m (s.alg.reduce m p) with
    | [] => false
    | [([], c)] => !Nat.beq (c % m) 0
    | [(x :: y :: a, c)] => !Nat.beq (c % m) 0 && (x :: y :: a).all fun v => s.isNz m f [([v], 1)]
    | q => (s.bucket 1).any (fun e => listEq e.args [q]) ||
        nzProd (s.isNz m f) q ((s.alg.prods.get (key (lead q).1)).getD [])

def St.has (m : Nat) (s : St) (r : Nat) (f : Known) : Bool :=
  match r, f.args with
  | 0, [a, b] => s.alg.same m a b
  | 1, [a] => s.isNz m 64 a
  | _, _ =>
    (s.bucket r).any (fun e => e.pt == f.pt && e.bits == f.bits && listEq e.args f.args) ||
    (s.bucket r).any (fun e => e.pt == f.pt && e.bits == f.bits && s.alg.sames m e.args f.args)

def St.learn (m : Nat) (s : St) (r : Nat) (f : Known) : St :=
  match r, f.args with
  | 0, [a, b] =>
    let t := s.alg.addRel m (sub m a b)
    { s with alg := bif linear a && !linear b && Nat.beq b.length 1 then t.addFac m a (t.facOf m b).1 (t.facOf m b).2 else t }
  | 1, [a] => bif Nat.beq (inv m (lead a).2 % m) 0 then s else s.push 1 ⟨[], [], [monic m a]⟩
  | 2, [] => s.push 2 ⟨[], (prim f.pt).2, []⟩
  | _, _ => s.push r f

/-- See to it that the combination is not zero: known, or required of the schedule. -/
def St.forbid (c : Cfg) (fin : List PLin) (s : St) (l : PLin) : St :=
  let p := prim (s.fold l)
  if p.1 % c.n = 0 then s.emit (.lin [] [l])
  else bif fin.contains p.2 || (s.bucket 2).any (fun e => e.pt == p.2 && e.args.isEmpty) ||
      (s.bucket 2).any (fun e => e.pt == (prim (norm l)).2 && (prim (norm l)).1 == p.1 && e.args.isEmpty) then s
  else (s.emit (.lin [] [p.2])).push 2 ⟨[], p.2, []⟩

def tblScale (c : Int) (T : Table) : Table := ⟨c * T.top, T.low.map (c * ·)⟩

def findLook (l : Look) : List (Look × Nat) → Option Nat
  | [] => none
  | (k, i) :: r => if k = l then some i else findLook l r

/-- The register of a table lookup. -/
def St.look (c : Cfg) (s : St) (l : Look) : Option (St × Nat) :=
  match findLook l s.looks with
  | some i => some (s, i)
  | none =>
    match l.base with
    | [(a, 0)] =>
      let t := c.tables.idxOf (tblScale a l.tbl)
      if c.tables.getD t default = tblScale a l.tbl then
        some ({ s.emit (.look t l.top l.low) with looks := (l, s.len) :: s.looks }, s.len)
      else none
    | _ => none

def St.lookAll (c : Cfg) (abs : Bool) (bits : List Sel) (pts : List PLin) : List Look → St → Option (St × List PLin)
  | [], s => some (s, [])
  | l :: r, s =>
    (s.look c ⟨l.tbl, s.fold (substL pts l.base), selSubst abs bits l.top, l.low.map (selSubst abs bits)⟩).bind
      fun x => (lookAll c abs bits pts r x.1).bind fun y => some (y.1, [(1, x.2)] :: y.2)

def evalP (m : Nat) (env : List Terms) (e : Expr) : Terms := (e.eval (env.map fun t => (⟨t⟩ : FPoly m))).t

def evalPs (m : Nat) (env : List Terms) (l : List Expr) : List Terms :=
  let env' := env.map fun t => (⟨t⟩ : FPoly m)
  l.map fun e => (e.eval env').t

/-- The value of an expression as a number times a product of factors. -/
def Alg.facE (m : Nat) (s : Alg) (env : List Terms) : Expr → Nat × Facs
  | .mul a b => ((facE m s env a).1 * (facE m s env b).1 % m, merge (facE m s env a).2 (facE m s env b).2)
  | .sq a => ((facE m s env a).1 * (facE m s env a).1 % m, merge (facE m s env a).2 (facE m s env a).2)
  | .smul c a => ((lead (const m c)).2 * (facE m s env a).1 % m, (facE m s env a).2)
  | .neg a => ((m - 1) * (facE m s env a).1 % m, (facE m s env a).2)
  | e => s.facOf m (s.reduce m (evalP m env e))

def Alg.eqFac (m : Nat) (s : Alg) (env : List Terms) (f : Pat) : Bool :=
  match f.rep, f.args with
  | 0, [a, b] => facEq (s.facE m env a) (s.facE m env b)
  | _, _ => false

def St.inst (m : Nat) (s : St) (abs : Bool) (bits : List Sel) (pt : PLin) (env : List Terms) (f : Pat) : Known :=
  ⟨f.bits.map (selSubst abs bits), pt, (evalPs m env f.args).map (s.alg.reduce m)⟩

def St.hasAll (m : Nat) (s : St) (abs : Bool) (bits : List Sel) (pts : List PLin) (env : List Terms)
    (l : List Pat) : Bool :=
  l.all fun f => s.alg.eqFac m env f || s.has m f.rep (s.inst m abs bits (s.fold (substL pts f.pt)) env f)

def St.learnAll (c : Cfg) (abs : Bool) (bits : List Sel) (pts : List PLin) (env : List Terms) : List Pat → St → St
  | [], s => s
  | f :: r, s =>
    let x := s.name c (substL pts f.pt)
    learnAll c abs bits pts env r (x.1.learn c.m f.rep (x.1.inst c.m abs bits x.2 env f))

def finPts (c : Cfg) (pts : List PLin) (s : St) : List Pat → List PLin
  | [] => []
  | f :: r => bif c.fin.contains f.rep then (prim (s.fold (substL pts f.pt))).2 :: finPts c pts s r else finPts c pts s r

def fresh (N : Nat) : Nat → List Terms
  | 0 => []
  | k + 1 => [([N], 1)] :: fresh (N + 1) k

/-- Values for the variables of a rule. -/
structure Inst where
  args : List Terms
  ghosts : List Terms
  pts : List PLin
  bits : List Sel
  deriving Repr, Inhabited

/-- Apply a rule whose results `outs` are known to be related to the arguments. -/
def St.apply (c : Cfg) (sp : Spec) (i : Inst) (outs : List Terms) (s : St) : Option St :=
  bif Nat.beq i.args.length sp.nArg && Nat.beq i.ghosts.length sp.nG && Nat.beq outs.length sp.nOut &&
      Nat.beq i.pts.length sp.nPt && (i.args ++ i.ghosts ++ outs).all (ok s.alg.N) &&
      Nat.blt 0 (s.alg.N % K) && Nat.blt (s.alg.N % K + sp.nH) K then
    (s.lookAll c sp.abs i.bits i.pts sp.looks).bind fun x =>
      let pts := i.pts ++ x.2
      bif x.1.hasAll c.m sp.abs i.bits pts (i.args ++ i.ghosts) sp.pre then
        let s₂ := (sp.forbid.map (substL pts)).foldl (St.forbid c (finPts c pts x.1 sp.pre)) x.1
        some (St.learnAll c sp.abs i.bits pts (i.args ++ i.ghosts ++ outs ++ fresh s₂.alg.N sp.nH) sp.post
          { s₂ with alg := { s₂.alg with N := s₂.alg.N + sp.nH } })
      else none
  else none

/-! ## Finding values for the variables of a rule (no proof rests on this) -/

structure Part where
  vars : List (Option Terms)
  pts : List (Option PLin)
  bits : List (Option Sel)
  deriving Inhabited

def bound (v : List (Option Terms)) : Expr → Bool
  | .var i => (v.getD i none).isSome
  | .const _ => true
  | .add a b | .sub a b | .mul a b => bound v a && bound v b
  | .neg a | .smul _ a | .sq a => bound v a

def monDiv : Mon → Mon → Option Mon
  | a, [] => some a
  | [], _ :: _ => none
  | x :: a, y :: b => bif Nat.beq x y then monDiv a b else (monDiv a (y :: b)).map (x :: ·)

def solve (m : Nat) (v : List (Option Terms)) : Expr → Terms → List (Option Terms)
  | .var i, t => v.set i (some t)
  | .neg a, t => solve m v a (neg m t)
  | .smul c a, t => solve m v a (mulTerm m [] (inv m (c % m).toNat) t)
  | .add a b, t =>
    bif bound v a then solve m v b (sub m t (evalP m (v.map (·.getD [])) a))
    else bif bound v b then solve m v a (sub m t (evalP m (v.map (·.getD [])) b)) else v
  | .sub a b, t =>
    bif bound v a then solve m v b (sub m (evalP m (v.map (·.getD [])) a) t)
    else bif bound v b then solve m v a (add m t (evalP m (v.map (·.getD [])) b)) else v
  | .mul a b, t =>
    let d := fun (e : Expr) =>
      match evalP m (v.map (·.getD [])) e with
      | [q] => t.mapM fun x => (monDiv x.1 q.1).map fun r => (r, x.2 * inv m q.2 % m)
      | q => (monDiv (lead t).1 (lead q).1).map fun r => [(r, (lead t).2 * inv m (lead q).2 % m)]
    bif bound v a then (match d a with | some r => solve m v b r | none => v)
    else bif bound v b then (match d b with | some r => solve m v a r | none => v) else v
  | _, _ => v

def matchArgs (m : Nat) (s : Alg) (deep : Bool) :
    List Expr → List Terms → List (Option Terms) → Option (List (Option Terms))
  | [], [], v => some v
  | e :: es, t :: ts, v =>
    bif bound v e then
      let d := s.reduce m (sub m (evalP m (v.map (·.getD [])) e) t)
      bif d.isEmpty || (deep && Nat.beq (s.sample m d) 0 && zeroX m s.defs 48 d) then matchArgs m s deep es ts v else none
    else matchArgs m s deep es ts (solve m v e t)
  | _, _, _ => none

def matchBits (abs : Bool) : List Sel → List Sel → List (Option Sel) → Option (List (Option Sel))
  | [], [], v => some v
  | p :: ps, t :: ts, v =>
    match abs, p with
    | false, .bit j =>
      match v.getD j none with
      | none => matchBits abs ps ts (v.set j (some t))
      | some u => if u = t then matchBits abs ps ts v else none
    | false, .nbit j =>
      match v.getD j none with
      | none => matchBits abs ps ts (v.set j (some (selNot t)))
      | some u => if selNot u = t then matchBits abs ps ts v else none
    | _, p => if p = t then matchBits abs ps ts v else none
  | _, _, _ => none

def matchPt (s : St) (p t : PLin) (v : List (Option PLin)) : Option (List (Option PLin)) :=
  bif p.all fun e => (v.getD e.2 none).isSome then
    (if s.fold (substL (v.map (·.getD [])) p) = t then some v else none)
  else
    match p with
    | [(c, j)] => bif t.all fun e => e.1 % c == 0 then some (v.set j (some (t.map fun e => (e.1 / c, e.2)))) else none
    | _ => some v

def matchFact (m : Nat) (s : St) (abs deep : Bool) (f : Pat) (p : Part) : List Known → Option Part
  | [] => none
  | e :: r =>
    match (matchBits abs f.bits e.bits p.bits).bind fun b => (matchPt s f.pt e.pt p.pts).bind fun q =>
        (matchArgs m s.alg deep f.args e.args p.vars).map fun v => Part.mk v q b with
    | some p => some p
    | none => matchFact m s abs deep f p r

def diffF : Facs → Facs → Option Facs
  | l, [] => some l
  | [], _ => none
  | a :: l, b :: r =>
    bif Nat.beq a.1 b.1 && termsEq a.2 b.2 then diffF l r
    else bif Nat.ble a.1 b.1 then (diffF l (b :: r)).map (a :: ·) else none
termination_by structural l => l

/-- A polynomial for the number times the product of the factors, if one is known. -/
def Alg.ofFac (m : Nat) (s : Alg) (c : Nat) : Facs → Option Terms
  | [] => some (mulTerm m [] c [([], 1)])
  | [a] => some (mulTerm m [] c a.2)
  | l => (s.prodOf l).map fun r => s.reduce m (mulTerm m [] c r)

def Alg.divide (m : Nat) (s : Alg) (p q : Terms) : Option Terms :=
  let a := s.facOf m p
  let b := s.facOf m q
  (diffF a.2 b.2).bind (s.ofFac m (a.1 * inv m b.1 % m))

/-- The multiplications that have `e` as an operand, unless `e` is squared: the result and the other operand. -/
def Alg.byOp (m : Nat) (s : Alg) (e : Terms) : List (Terms × Terms) :=
  let l := ((s.ops.get (hashP (monic m e))).getD []).filter fun o => termsEq o.1 (monic m e)
  bif l.any fun o => termsEq (monic m o.2.2) o.1 then [] else
  l.map fun o => (o.2.1, mulTerm m [] (inv m (lead e).2) o.2.2)

def matchAll (m : Nat) (s : St) (abs : Bool) : List Pat → Part → Part
  | [], p => p
  | f :: r, p =>
    match f.rep, f.args with
    | 0, [.var i, .mul e (.var j)] =>
      let env := p.vars.map (·.getD [])
      matchAll m s abs r { p with vars :=
        (bif !bound p.vars e then p.vars else
        bif bound p.vars (.var i) then
          (bif bound p.vars (.var j) then p.vars else
            match s.alg.divide m (env.getD i []) (s.alg.reduce m (evalP m env e)) with
            | some q => p.vars.set j (some q)
            | none => solve m p.vars (.mul e (.var j)) (env.getD i []))
        else bif bound p.vars (.var j) then p.vars.set i (some (s.alg.reduce m (evalP m env (.mul e (.var j))))) else
          let x := s.alg.reduce m (evalP m env e)
          match (s.alg.byOp m x).getLast? with
          | some o => (p.vars.set i (some o.1)).set j (some o.2)
          | none => (p.vars.set i (some x)).set j (some [([], 1)])) }
    | 0, [a, b] =>
      matchAll m s abs r { p with vars :=
        (bif bound p.vars a then
          (bif bound p.vars b then p.vars else solve m p.vars b (s.alg.reduce m (evalP m (p.vars.map (·.getD [])) a)))
        else bif bound p.vars b then solve m p.vars a (s.alg.reduce m (evalP m (p.vars.map (·.getD [])) b))
        else p.vars) }
    | 1, _ => matchAll m s abs r p
    | _, _ =>
      match matchFact m s abs false f p (s.bucket f.rep) with
      | some p => matchAll m s abs r p
      | none => matchAll m s abs r ((matchFact m s abs true f p (s.bucket f.rep)).getD p)

/-- The use of a rule.  Values that are given are expressions in the local values (the arguments and results of
the current step, then the results of programs applied virtually since), or, if `glob`, in the elements of the
steps; the others are found among the facts, the newest first. -/
structure Use where
  rule : Nat
  vars : List (Option Expr) := []
  pts : List (Option PLin) := []
  bits : List (Option Sel) := []
  glob : Bool := false
  /-- values given as polynomials -/
  raw : List (Option Terms) := []
  /-- divide these variables by the number that the factors of the expression leave -/
  unit : Option (Expr × List Nat) := none
  /-- for `each`: only facts whose first element is a multiple of this one -/
  like : Option Expr := none
  /-- the program may make so many new ghosts -/
  max : Nat := 65536
  deriving Repr, Inhabited

def globE (m : Nat) : Expr → Terms
  | .var i => [([K * i], 1)]
  | .const c => const m c
  | .add a b => add m (globE m a) (globE m b)
  | .sub a b => sub m (globE m a) (globE m b)
  | .neg a => neg m (globE m a)
  | .smul c a => mul m (const m c) (globE m a)
  | .mul a b => mul m (globE m a) (globE m b)
  | .sq a => mul m (globE m a) (globE m a)

def pad {α : Type} (n : Nat) (l : List (Option α)) : List (Option α) := l ++ List.replicate (n - l.length) none

def St.part (m : Nat) (s : St) (sp : Spec) (u : Use) (loc : List Terms) (given : List Terms) : Part :=
  let hint := u.vars.map fun o => o.map fun e => s.alg.reduce m (bif u.glob then globE m e else evalP m loc e)
  let p := matchAll m s sp.abs sp.pre
    ⟨pad (sp.nArg + sp.nG) (given.map some ++ (u.raw ++ hint.drop u.raw.length).drop given.length),
      pad (sp.nPt + sp.looks.length) u.pts, pad sp.nBit u.bits⟩
  match u.unit with
  | none => p
  | some (e, l) =>
    let i := inv m (s.alg.facE m (p.vars.map (·.getD [])) e).1
    { p with vars := l.foldl (fun v j => v.set j ((v.getD j none).map (mulTerm m [] i))) p.vars }

def St.infer (m : Nat) (s : St) (sp : Spec) (u : Use) (loc : List Terms) (given : List Terms) : Inst :=
  let p := s.part m sp u loc given
  let v := p.vars.map (·.getD [])
  ⟨v.take sp.nArg, v.drop sp.nArg, (p.pts.take sp.nPt).map (·.getD []), p.bits.map (·.getD .zero)⟩

/-! ## Following the steps -/

def linP (m : Nat) (l : Arith.Net.Lin) : Terms :=
  l.terms.foldr (fun e p => add m (mulTerm m [K * e.1] 1 (const m e.2)) p) (const m l.c)

def outP (base : Nat) : Nat → List Terms
  | 0 => []
  | k + 1 => [([K * base], 1)] :: outP (base + 1) k

/-- `over` is the statement "the point is (X / Z^2, N / (2 Z^3))" with arguments X, N, Z, or its form with a sign.  `diff`, `lift`,
`plus`, `minus`, `addSym`, `subSym` are the numbers of the rules for the difference of x-coordinates, the change of denominator, and
sum and difference in two forms.  Only the newest `depth` facts are looked at. -/
structure Auto where
  over : Nat
  diff : Nat
  lift : Nat
  plus : Nat
  minus : Nat
  addSym : Nat
  subSym : Nat
  /-- rules for sums and for differences whose slope is given, and the ghosts that they may make -/
  slopePlus : List Nat := []
  slopeMinus : List Nat := []
  ghosts : Nat := 1
  /-- try every candidate for the slope, not the first only -/
  every : Bool := false
  depth : Nat := 65536
  rounds : Nat := 16
  /-- if not empty, only facts whose x-coordinate has one of these indeterminates at its head -/
  only : List Nat := []
  /-- add those of the local values -/
  near : Bool := true
  deriving Repr, Inhabited

def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (b, a)) ++ pairsOf l

/-- The first of each class. -/
def firsts {α : Type} (eq : α → α → Bool) : List α → List α → List α
  | [], acc => acc.reverse
  | x :: l, acc => bif acc.any (eq x) then firsts eq l acc else firsts eq l (x :: acc)

def Auto.facts (a : Auto) (s : St) : List Known :=
  let t : Trie Unit := a.only.foldl (fun t v => t.set v ()) .empty
  List.filter (fun k => a.only.isEmpty || (t.get ((lead (k.args.getD 0 [])).1.headD 0)).isSome) <|
  firsts (fun e k => e.pt == k.pt && termsEq (e.args.getD 2 []) (k.args.getD 2 [])) ((s.bucket a.over).take a.depth) []

def Auto.lifts (a : Auto) (m : Nat) (s : St) : List (List Use) :=
  let fs := a.facts s
  let frames := (fs.map fun k => k.args.getD 2 []).eraseDups
  (firsts (fun (u w : List Use) => (u.headD default).pts == (w.headD default).pts &&
    (u.headD default).raw.getD 5 none == (w.headD default).raw.getD 5 none) · []) <|
  fs.flatMap fun k => frames.filterMap fun g =>
    let f := s.alg.facOf m (k.args.getD 2 [])
    let g' := s.alg.facOf m g
    bif fs.any (fun e => e.pt == k.pt && termsEq (e.args.getD 2 []) g) then none else
    (diffF g'.2 f.2).bind fun r =>
      let c := g'.1 * inv m f.1 % m
      let find := fun (x : Terms) (c : Nat) (r : Facs) =>
        bif r.isEmpty then some (mulTerm m [] c x) else
        (s.alg.prodOf (merge (s.alg.facOf m x).2 r)).map (mulTerm m [] (c * (s.alg.facOf m x).1 % m))
      (find (k.args.getD 0 []) (c * c % m) (merge r r)).bind fun x =>
        (find (k.args.getD 1 []) (c * c * c % m) (merge r (merge r r))).map fun n =>
          [{ rule := a.lift, raw := (k.args ++ [x, n, g]).map some, pts := [some k.pt] }]

/-- The multiplications of `e` with up to `k` further operands. -/
def Alg.multiples (m : Nat) (s : Alg) : Nat → Terms → List Terms
  | 0, e => [e]
  | k + 1, e => e :: (((s.ops.get (hashP (monic m e))).getD []).filter fun o =>
      termsEq o.1 (monic m e) && !termsEq (monic m o.2.2) o.1).flatMap fun o => multiples m s k (s.reduce m o.2.1)

def Alg.isSquared (m : Nat) (s : Alg) (e : Terms) : Bool :=
  ((s.ops.get (hashP (monic m e))).getD []).any fun o => termsEq o.1 (monic m e) && termsEq (monic m o.2.2) o.1

/-- Values of `t, M₁, M₂, A₁, A₂` for the slope `(n₁ - n₂) / d`: `Mᵢ d = Aᵢ t`, `A₁ - A₂ = n₁ - n₂`, and `M₁ - M₂` is squared. -/
def Alg.slopes (m : Nat) (s : Alg) (d n₁ n₂ : Terms) : List (List Terms) :=
  let cof := fun (e : Terms) => (s.multiples m 3 e).filterMap fun r =>
    let a := s.facOf m r
    let b := s.facOf m e
    (diffF a.2 b.2).map fun l => (mulTerm m [] (b.1 * inv m a.1 * inv m (s.facOf m d).1 % m) r, l)
  let t := fun (l : Facs) => s.ofFac m 1 (merge l (s.facOf m d).2)
  ((cof (sub m n₁ n₂)).filterMap fun (r, l) =>
    bif s.isSquared m r then (t l).map fun t => [t, r, [], sub m n₁ n₂, []] else none) ++
  (cof n₁).flatMap fun (r, l) => (cof n₂).filterMap fun (r', l') =>
    bif termsEq' l l' && s.isSquared m (sub m r r') then (t l).map fun t => [t, r, r', n₁, n₂] else none

def Auto.slopes (a : Auto) (m : Nat) (s : St) : List (List Use) :=
  let fs := a.facts s
  let isOp := fun (e : Terms) => ((s.alg.ops.get (hashP (monic m e))).getD []).any fun o => termsEq o.1 (monic m e)
  let l := (pairsOf fs).flatMap fun (p, q) =>
    let d := sub m (p.args.getD 0 []) (q.args.getD 0 [])
    bif termsEq (p.args.getD 2 []) (q.args.getD 2 []) && p.bits == q.bits && isOp d then
      [false, true].filterMap fun minus =>
        let pt := s.fold (p.pt ++ scale (bif minus then -1 else 1) q.pt)
        bif fs.any (fun e => e.pt == pt || e.pt == scale (-1) pt) then none else
        let vs := s.alg.slopes m d (p.args.getD 1 []) ((bif minus then neg m else id) (q.args.getD 1 []))
        bif vs.isEmpty then none else some (p, q, minus, bif a.every then vs else vs.take 1)
    else []
  let use := fun (r : Nat) (p q : Known) (v : List Terms) =>
    ({ rule := r, raw := (p.args ++ q.args.take 2 ++ v).map some, pts := [some p.pt, some q.pt] } : Use)
  l.map (fun (p, q, _) => [use a.diff p q []]) ++ l.map fun (p, q, minus, vs) =>
    let us := vs.flatMap fun v =>
      -- with the points exchanged the sum keeps `t` and `M`, the difference turns `M`
      let v' := bif minus then v.take 1 ++ (v.drop 1).take 2 |>.zipIdx.map (fun e => bif Nat.beq e.2 0 then e.1 else neg m e.1)
        else v.take 3
      let v' := v' ++ (v.drop 3).map (bif minus then id else neg m)
      (bif minus then a.slopeMinus else a.slopePlus).flatMap fun r => [use r p q v, use r q p v']
    (List.range (a.ghosts + 1)).flatMap fun g => us.map fun u => { u with max := g }

def Auto.sums (a : Auto) (m : Nat) (s : St) : List (List Use) :=
  let fs := a.facts s
  let isOp := fun (e : Terms) => ((s.alg.ops.get (hashP (monic m e))).getD []).any fun o => termsEq o.1 (monic m e)
  let l := (pairsOf fs).flatMap fun (p, q) =>
    bif termsEq (p.args.getD 2 []) (q.args.getD 2 []) && p.bits == q.bits && isOp (sub m (p.args.getD 0 []) (q.args.getD 0 [])) then
      [false, true].filterMap fun minus =>
        let n := (bif minus then add m else sub m) (p.args.getD 1 []) (q.args.getD 1 [])
        let pt := s.fold (p.pt ++ scale (bif minus then -1 else 1) q.pt)
        bif isOp n && !fs.any (fun e => e.pt == pt || e.pt == scale (-1) pt) then some (p, q, minus) else none
    else []
  let use := fun (r : Nat) (p q : Known) =>
    ({ rule := r, raw := (p.args ++ q.args.take 2).map some, pts := [some p.pt, some q.pt], max := 1,
       unit := some (.mul (.sub (.var 0) (.var 3)) (.var 5), [5, 6]) } : Use)
  l.map (fun (p, q, _) => [{ use a.diff p q with unit := none }]) ++ l.map fun (p, q, minus) =>
    let us := bif minus then [use a.minus p q, use a.minus q p, use a.subSym p q]
      else [use a.plus p q, use a.plus q p, use a.addSym p q]
    us.map (fun u => { u with max := 0 }) ++ us

def Auto.search (a : Auto) (m : Nat) (s : St) : List (List Use) :=
  bif a.slopePlus.isEmpty then a.sums m s else a.slopes m s

inductive Act where
  /-- learn the equations of the current step, which runs a program -/
  | inline
  | use (u : Use)
  /-- the first use that goes through -/
  | try (us : List Use)
  /-- the use with its first variables taken from one of the newest `d` facts of kind `r` -/
  | each (u : Use) (r d : Nat)
  /-- the same for each of these facts, where it goes through -/
  | all (u : Use) (r d : Nat)
  /-- the factors of products that are known not to be zero are not zero -/
  | spread
  /-- find sums of points over common denominators among the products -/
  | auto (a : Auto)
  deriving Repr, Inhabited

def Alg.define (m : Nat) : List Terms → Nat → Alg → Alg
  | [], _, s => s
  | q :: r, b, s =>
    define m r (b + 1) (Alg.addRel m { s with defs := s.defs.set (K * b) q, smp := s.smp.set (K * b) (s.sample m q) } (sub m q [([K * b], 1)]))

def St.use (c : Cfg) (cur : Option Arith.Net.FStep) (u : Use) (s : St) (loc : List Terms) :
    Option (St × List Terms) :=
  match c.rules[u.rule]?, cur with
  | some (.real id sp), some f =>
    bif Nat.beq id f.id then
      let a := f.args.map fun l => s.alg.reduce c.m (linP c.m l)
      (s.apply c sp { s.infer c.m sp u loc a with args := a } (outP f.base f.n)).bind fun s => some (s, loc)
    else none
  | some (.virt p sp), _ =>
    let i := s.infer c.m sp u loc []
    (s.alg.evalSlp c.m p i.args).bind fun x =>
      bif Nat.ble x.1.N (s.alg.N + u.max) then
        (St.apply c sp i x.2 { s with alg := x.1 }).bind fun s => some (s, loc ++ x.2)
      else none
  | _, _ => none

def St.try (c : Cfg) (cur : Option Arith.Net.FStep) (s : St) (loc : List Terms) : List Use → Option (St × List Terms)
  | [] => none
  | u :: r =>
    match s.use c cur u loc with
    | some x => some x
    | none => St.try c cur s loc r

def St.tryAll (c : Cfg) : List (List Use) → St → St
  | [], s => s
  | l :: r, s =>
    match s.try c none [] l with
    | some x => tryAll c r x.1
    | none => tryAll c r s

/-- The operands of the known products with the result `q`. -/
def operands (q : Terms) : List (Terms × Terms × Terms) → List Terms
  | [] => []
  | (r, a, b) :: l => bif termsEq r q then a :: b :: operands q l else operands q l

/-- All polynomials of the list are not zero; `seen` only saves work. -/
def St.spread (m : Nat) : Nat → List Terms → Trie (List Terms) → St → St
  | 0, _, _, s => s
  | _, [], _, s => s
  | f + 1, p :: l, seen, s =>
    let r := s.alg.reduce m p
    let q := monic m r
    bif isConst q || Nat.beq (inv m (lead r).2 % m) 0 || ((seen.get (hashP q)).getD []).any (termsEq q) then
      spread m f l seen s
    else
      spread m f (operands q ((s.alg.prods.get (key (lead q).1)).getD []) ++ l)
        (seen.set (hashP q) (q :: (seen.get (hashP q)).getD [])) (s.push 1 ⟨[], [], [q]⟩)

def nzArgs : List Known → List Terms
  | [] => []
  | k :: l => match k.args with
    | [a] => a :: nzArgs l
    | _ => nzArgs l

def St.auto (c : Cfg) (a : Auto) : Nat → St → St
  | 0, s => s
  | k + 1, s =>
    let s₁ := s.tryAll c (a.lifts c.m s)
    let s₂ := s₁.tryAll c (a.search c.m s₁)
    bif Nat.beq (s₂.bucket a.over).length (s.bucket a.over).length then s₂ else auto c a k s₂

/-- After `inline` the values of all variables of the program follow the local values. -/
def St.act (c : Cfg) (cur : Option Arith.Net.FStep) (a : Act) (s : St) (loc : List Terms) :
    Option (St × List Terms) :=
  match a, cur with
  | .inline, none => none
  | .inline, some f =>
    match c.progs.lookup f.id with
    | none => none
    | some p =>
      (s.alg.evalLines c.m p.lines (f.args.map fun l => s.alg.reduce c.m (linP c.m l))).bind fun x =>
        bif Nat.beq p.outs.length f.n then
          some ({ s with alg := x.1.define c.m (p.outs.map fun i => x.2.getD i []) f.base }, loc ++ x.2)
        else none
  | .use u, cur => s.use c cur u loc
  | .try us, cur => s.try c cur loc us
  | .each u r d, cur =>
    let l := match u.like with
      | none => s.bucket r
      | some e =>
        let x := monic c.m (s.alg.reduce c.m (bif u.glob then globE c.m e else evalP c.m loc e))
        (s.bucket r).filter fun k => termsEq (monic c.m (s.alg.reduce c.m (k.args.headD []))) x
    s.try c cur loc ((l.take d).map fun k => { u with raw := k.args.map some })
  | .all u r d, _ =>
    some (s.tryAll c (((s.bucket r).take d).reverse.map fun k => [{ u with raw := k.args.map some }]), loc)
  | .spread, _ => some (s.spread c.m 1000000 (nzArgs (s.bucket 1)) .empty, loc)
  | .auto a, _ => some (s.auto c { a with only := a.only ++ bif a.near then loc.flatMap fun p => p.map (·.1.headD 0) else [] } a.rounds, loc)

def St.acts (c : Cfg) (cur : Option Arith.Net.FStep) : List Act → St → List Terms → Option St
  | [], s, _ => some s
  | a :: r, s, loc => (s.act c cur a loc).bind fun x => acts c cur r x.1 x.2

/-- The first plan that goes through. -/
def St.plans (c : Cfg) (cur : Option Arith.Net.FStep) (s : St) (loc : List Terms) : List (List Act) → Option St
  | [] => none
  | p :: r =>
    match s.acts c cur p loc with
    | some s => some s
    | none => plans c cur s loc r

def St.bump (s : St) (b : Nat) : St :=
  bif Nat.blt s.alg.N (K * b + 1) then { s with alg := { s.alg with N := K * b + 1 } } else s

/-- For the step with a given number, the plans to try. -/
abbrev Script := Nat → Arith.Net.FStep → List (List Act)

def St.run (c : Cfg) (sc : Script) : List Arith.Net.FStep → Nat → St → St
  | [], _, s => s
  | f :: r, i, s =>
    match (s.bump (f.base - 1)).plans c (some f) (f.args.map (linP c.m) ++ outP f.base f.n) (sc i f) with
    | some s => run c sc r (i + 1) s
    | none => run c sc r (i + 1) { s with log := i :: s.log }

def St.start (len : Nat) (steps : List Step) (looks : List (Look × Nat)) : St :=
  ⟨⟨1, .empty, .empty, .empty, .empty, .empty, .empty, .empty⟩, .empty, steps, len, looks, []⟩

def stepBelow (n : Nat) : Step → Bool
  | .look .. => true
  | .lin o f => o.all (fun e => Nat.blt e.2 n) && f.all fun l => l.all fun e => Nat.blt e.2 n
  | _ => false

/-- Every step names earlier registers only. -/
def wf : List Step → Nat → Bool
  | [], n => Nat.beq n 0
  | st :: r, n => Nat.blt 0 n && stepBelow (n - 1) st && wf r (n - 1)

/-- What a whole computation is checked against: facts about the `nIn` inputs, in which point 0 is the base point
and bits are those of the recoded scalar; acts before and after the steps; the statement to be shown of the
results. -/
structure Job where
  nIn : Nat
  init : List Pat
  first : List Act := []
  last : List Act := []
  rep : Nat
  deriving Repr, Inhabited

def Job.state (j : Job) (c : Cfg) (sc : Script) (fs : List Arith.Net.FStep) : Option St :=
  ((St.learnAll c true [] [[(1, 0)]] (outP 0 j.nIn) j.init
      ((St.start 1 [.look 0 .one []] []).push 2 ⟨[], [(1, 0)], []⟩)).acts c none j.first (outP 0 j.nIn)).bind fun s =>
    (s.run c sc fs 0).acts c none j.last []

def findPt (m : Nat) (s : St) (a : List Terms) : List Known → Option PLin
  | [] => none
  | e :: r => bif e.bits.isEmpty && s.alg.sames m e.args a then some e.pt else findPt m s a r

/-- The schedule whose result the elements `res` represent.  Steps for which no plan goes through are skipped.  That the
steps can hold together (new numbers for results, no forward reference) is not tested: see `netOk`. -/
def Job.check (j : Job) (c : Cfg) (sc : Script) (fs : List Arith.Net.FStep) (res : List Arith.Net.Lin) :
    Option Schedule :=
  (j.state c sc fs).bind fun s =>
    (findPt c.m s (res.map (linP c.m)) (s.bucket j.rep)).bind fun l =>
      bif wf (.lin l [] :: s.steps) (s.len + 1) && c.tables.getD 0 default == ⟨1, []⟩ &&
          (Step.lin l [] :: s.steps).reverse[0]? == some (.look 0 .one []) then
        some ⟨c.tables, (.lin l [] :: s.steps).reverse, s.len⟩
      else none

/-- The checker gives a schedule that has the value `α x + β` and is safe on ranges that cover `lo ≤ x ≤ hi`, but for
the members of `E`. -/
def Job.accepts (j : Job) (c : Cfg) (sc : Script) (fs : List Arith.Net.FStep) (res : List Arith.Net.Lin)
    (lo hi : Nat) (ranges : List Range) (α β : Int) (E : List Nat) : Bool :=
  match j.check c sc fs res with
  | none => false
  | some S => covers lo hi (ranges.map fun r => (r.lo, r.hi)) && ranges.all fun r => S.accepts c.n r { α := α, β := β } E

/-! ## A rule for a sequence of steps -/

def lookRegs (n : Nat) : List Look → List (Look × Nat)
  | [] => []
  | l :: r => (l, n) :: lookRegs (n + 1) r

def Spec.state (sp : Spec) (c : Cfg) (sc : Script) (first last : List Act) (fs : List Arith.Net.FStep) : Option St :=
  let pts : List PLin := (List.range (sp.nPt + sp.looks.length)).map fun i => [(1, i)]
  let s := St.start (sp.nPt + sp.looks.length) [] (lookRegs sp.nPt sp.looks)
  let env := outP 0 sp.nArg ++ fresh 1 sp.nG
  ((St.learnAll c true [] pts env (sp.forbid.map (fun l => { rep := 2, pt := l }) ++ sp.pre)
      { s with alg := { s.alg with N := 1 + sp.nG } }).acts c none first env).bind fun s =>
    (s.run c sc fs 0).acts c none last []

/-- The rule holds of the sequence of steps with the results `res`. -/
def Spec.check (sp : Spec) (c : Cfg) (sc : Script) (first last : List Act) (fs : List Arith.Net.FStep)
    (res : List Arith.Net.Lin) : Bool :=
  match sp.state { c with name := false } sc first last fs with
  | none => false
  | some s =>
    let pts : List PLin := (List.range (sp.nPt + sp.looks.length)).map fun i => [(1, i)]
    let env := outP 0 sp.nArg ++ fresh 1 sp.nG ++ res.map (linP c.m)
    let h := ((matchAll c.m s true sp.post ⟨pad (env.length + sp.nH) (env.map fun t => some (s.alg.reduce c.m t)),
      pts.map some, []⟩).vars.drop env.length).map (·.getD [])
    s.steps.isEmpty && (sp.looks.all fun l => l.base.all fun e => Nat.blt e.2 sp.nPt) && Nat.blt (1 + sp.nG) K &&
      Nat.beq h.length sp.nH && s.hasAll c.m true [] pts (env ++ h) sp.post

end NistP.Link
