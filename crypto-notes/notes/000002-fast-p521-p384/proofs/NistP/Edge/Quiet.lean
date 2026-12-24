import NistP.Edge.QuietDef
/-!
# A checker of constant time

Each value gets a type: `flat` (the same in both of two runs, and not a pointer), `ptr l` (the same, and if it is a
pointer, the bytes of its object that are public are those that `l` says), `pub` (the same) or `sec` (anything).
Branches, addresses, shift counts, divisions, comparisons and counts of zeros take public operands only; a secret value is
stored only where no byte is public.  Each function may have several signatures, which an untrusted search finds;
`QuietSound` proves that what the checker accepts meets `Quiet`.
-/
namespace NistP.Edge.Q

/-- Which bytes of the object of a pointer are public, relative to the pointer: none, all, or `n` from `a` on;
or the pointer is into constant object `g`, at `r` modulo `m`. -/
inductive Lay where
  | none | all | range (a : Int) (n : Nat) | tab (g m r : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive T where
  | flat | ptr (l : Lay) | pub | sec
  | fns (ks : List Nat)      -- a number, or one of these functions
  deriving DecidableEq, Repr, Inhabited

def T.le : T → T → Bool
  | .flat, _ => true
  | .ptr l, .ptr l' => l == l' || (l matches .tab ..) && l' == .all
  | .fns a, .fns b => a.all b.contains
  | .fns _, .pub | .fns _, .sec => true
  | .ptr _, .pub | .ptr _, .sec | .pub, .pub | .pub, .sec | .sec, .sec => true
  | _, _ => false

def T.isPub (t : T) : Bool := t != .sec

def T.join (a b : T) : T :=
  if a.le b then b else if b.le a then a else
  match a, b with
  | .fns x, .fns y => .fns (x ++ y)
  | _, _ => if a.isPub && b.isPub then .pub else .sec

/-- The bytes from `0` up to `c` hold no public byte. -/
def Lay.clear (c : Nat) : Lay → Bool
  | .none => true
  | .all | .tab .. => false
  | .range a k => k == 0 || a + k ≤ 0 || c ≤ a

/-- The bytes from `0` up to `c` are all public. -/
def Lay.full (c : Nat) : Lay → Bool
  | .none => c == 0
  | .all | .tab .. => true
  | .range a k => a ≤ 0 && c ≤ a + k

def Lay.shift (d : Int) : Lay → Lay
  | .range a k => .range (a - d) k
  | .tab g m r => .tab g m ((r + d) % m).toNat
  | l => l

/-- A type given by a code: 0 secret, 1 flat, 2 public, 3 no public byte, 4 all public, 5 + i type `i` of the list. -/
def decodeT (ats : List T) (c : Nat) : T :=
  match c with
  | 0 => .sec | 1 => .flat | 2 => .pub | 3 => .ptr .none | 4 => .ptr .all
  | i + 5 => ats.getD i .sec

/-- One way to call a function: the types of its parameters and of its value, and of its variables (four bits each,
parameters first). -/
structure Sig where
  params : List T
  ret : T
  vars : Nat
  ats : List T := []
  deriving DecidableEq, Repr, Inhabited

/-- A number for a name: its bytes in radix 512. -/
def key (s : String) : Nat := s.toByteArray.data.toList.foldr (fun c a => c.toNat + 1 + 512 * a) 0

/-- What the checker is told: the signatures of functions of the program by the number of their names, the numbers of
the functions outside that may be called, and among those the ones whose value is public. -/
structure Plan where
  sigs : List (Nat × List Sig)
  far : List Nat
  fixed : List Nat
  layouts : Bool := false    -- local objects may hold public bytes
  tabs : List Nat := []      -- constant objects whose pointers and functions are followed
  deriving Repr, Inhabited

/-- The first signature whose parameters take the arguments. -/
def pick (l : List Sig) (ts : List T) : Option Sig :=
  l.find? fun s => s.params.length == ts.length && (ts.zip s.params).all fun x => x.1.le x.2

/-- The type of the value of a call: by a signature for a function of the program, and for one outside, whose arguments
have to be public and may point only where no byte is public. -/
def callT (K : Plan) (f : Nat) (ts : List T) : Option T :=
  match K.sigs.lookup f with
  | some l => (pick l ts).map (·.ret)
  | none =>
    if K.far.contains f && ts.all (fun t => t == .flat || t == .ptr .none) then
      some (if K.fixed.contains f then .pub else .sec)
    else none

def callAny (K : Plan) (ts : List T) : List Nat → Option T
  | [] => some .flat
  | f :: r => do let a ← callT K f ts; let b ← callAny K ts r; some (a.join b)

/-- The type of a constant in one of `n` constant objects. -/
def valT (n : Nat) : Option Val → T
  | some (.ptr p) => if p.blk < n then .ptr (.tab p.blk 0 p.off) else .pub
  | some (.fn f) => .fns [key f]
  | _ => .flat

/-- The type of what `n` bytes hold at the multiples of `m`. -/
def scan (nD n m : Nat) : Nat → List Cell → T
  | 0, _ => .pub
  | k + 1, l => if l.isEmpty then .flat else (valT nD (decode (l.take n))).join (if m == 0 then .flat else scan nD n m k (l.drop m))

/-- The same at `r` modulo `m` in constant object `g`. -/
def tabT (P : Program) (n g m r : Nat) : T := scan P.data.length n m 64 (((P.data.getD g default).2.flatMap Init.cells).drop r)

section
variable (P : Program) (K : Plan) (ats : List T) (E : Nat) (R : T)

def var (x : Nat) : T := decodeT ats ((E >>> (4 * x)) % 16)

/-- What may be the type of the pointer of a new object. -/
def T.fresh (layouts : Bool) : T → Bool
  | .ptr (.tab ..) => false
  | .ptr .none | .pub => true
  | .ptr _ => layouts
  | _ => false

def obs (o : Op) (a b : T) : Bool :=
  match o with
  | .div | .mod | .lt | .le | .gt | .ge | .eq | .ne => a.isPub && b.isPub
  | .shl | .shr => b.isPub
  | .ctz | .clz => a.isPub
  | _ => true

def stepT (size : Int) (t : Ty) (i : Code) : T → T
  | .ptr l => match i, l with
    | _, .none => .ptr .none
    | _, .all => .ptr .all
    | .num k, l => .ptr (l.shift (size * t.val k))
    | _, .tab g 0 r => if 0 ≤ size then .ptr (.tab g size.toNat (r % size.toNat)) else .ptr .all
    | _, .tab .. => .ptr .all
    | _, _ => .pub
  | .flat => .flat
  | _ => .pub

def narrowT (n : Code) : T → T
  | .ptr (.range a k) => match n with
    | .num c => if (Lay.range a k).clear c then .ptr .none else if (Lay.range a k).full c then .ptr .all else .ptr (.range a k)
    | _ => .ptr (.range a k)
  | t => t

def loadT (n : Nat) : T → T
  | .ptr (.tab g m r) => tabT P n g m r
  | .ptr l => if l.full n then .pub else .sec
  | _ => .sec

/-- A secret value may be stored in the `n` bytes that a pointer of this type points to. -/
def hides (n : Code) : T → Bool
  | .ptr .none | .flat => true      -- through what is no pointer nothing is stored
  | .ptr l => match n with | .num c => l.clear c | _ => false
  | _ => false

/-- A copy keeps what is public apart. -/
def copies (n : Code) (td ts : T) : Bool :=
  hides n td || match ts with
    | .ptr .all | .ptr (.tab ..) => true
    | .ptr (.range ..) => td == ts
    | _ => false

mutual
def ty : Code → Option T
  | .unset | .num _ | .stop => some .flat
  | .fn f => some (.fns [key f])
  | .glob g => if g < P.data.length then some (.ptr (if K.tabs.contains g then .tab g 0 0 else .all)) else none
  | .get x => some (var ats E x)
  | .set x e => do let t ← ty e; if t.le (var ats E x) then some t else none
  | .bin o _ a b => do
    let ta ← ty a
    let tb ← ty b
    if obs o ta tb then some (if ta.isPub && tb.isPub then .flat else .sec) else none
  | .cast _ _ a => do let ta ← ty a; some (if ta.isPub then .flat else .sec)
  | .step size t p i => do
    let tp ← ty p
    let ti ← ty i
    if tp.isPub && ti.isPub then some (stepT size t i tp) else none
  | .narrow p n => do
    let tp ← ty p
    let tn ← ty n
    if tp.isPub && tn.isPub then some (narrowT n tp) else none
  | .span p => do let tp ← ty p; if tp.isPub then some .flat else none
  | .toInt _ | .toPtr _ => none
  | .load n p => do let tp ← ty p; if tp.isPub then some (loadT P n tp) else none
  | .store n p v => do
    let tp ← ty p
    let tv ← ty v
    if tp.isPub && (tv.isPub || hides (.num n) tp) then some tv else none
  | .probe _ p => do let tp ← ty p; if tp.isPub then some .flat else none
  | .copy _ d s n => do
    let td ← ty d
    let ts ← ty s
    let tn ← ty n
    if td.isPub && ts.isPub && tn.isPub && copies n td ts then some td else none
  | .fill d v n => do
    let td ← ty d
    let tv ← ty v
    let tn ← ty n
    if td.isPub && tn.isPub && tv.isPub then some td else none
  | .apart p n q k => do let _ ← ty p; let _ ← ty n; let _ ← ty q; let _ ← ty k; some .flat
  | .alloca n => do let tn ← ty n; if tn.isPub then some (.ptr .none) else none
  | .scope x n _ body => do
    let tn ← ty n
    let tb ← ty body
    if tn.isPub && (var ats E x).fresh K.layouts then some tb else none
  | .seq a b => do let _ ← ty a; ty b
  | .ite c a b => do
    let tc ← ty c
    let ta ← ty a
    let tb ← ty b
    if tc.isPub then some (ta.join tb) else none
  | .loop body next => do let _ ← ty body; let _ ← ty next; some .flat
  | .brk | .cont => some .flat
  | .ret e => do let t ← ty e; if t.le R then some .flat else none
  | .call f args => do
    let tf ← ty f
    let ts ← tys args
    match tf with
    | .fns ks => callAny K ts ks
    | .flat => some .flat
    | _ => none
  | .nil | .arg .. => none

def tys : Code → Option (List T)
  | .nil => some []
  | .arg a r => do let t ← ty a; let ts ← tys r; some (t :: ts)
  | _ => none
end
end

/-- The function meets the signature. -/
def Sig.fits (P : Program) (K : Plan) (F : Func) (s : Sig) : Bool :=
  F.params == s.params.length && F.params ≤ F.vars &&
    s.params.zipIdx.all (fun x => x.1.le (var s.ats s.vars x.2)) &&
    (ty P K s.ats s.vars s.ret F.body).isSome

def Plan.covers (P : Program) (K : Plan) (f : String × Func) : Bool := ((K.sigs.lookup (key f.1)).getD []).all (Sig.fits P K f.2)

/-- Every signature that the plan gives for a function of the program is met, the plan names no other function, and
none of the program among those outside. -/
def Plan.ok (P : Program) (K : Plan) : Bool :=
  P.funcs.all (K.covers P) &&
  K.sigs.all (fun e => P.funcs.any (key ·.1 == e.1)) &&
  K.far.all (fun k => !P.funcs.any (key ·.1 == k))

/-- The signature at the entry: the secret places secret, the others public. -/
def entry (n : Nat) (secret : List Nat) : List T := (List.range n).map fun i => if i ∈ secret then .sec else .ptr .none

/-- The function is of the program and has a signature for these arguments. -/
def Plan.enters (P : Program) (K : Plan) (f : String) (secret : List Nat) : Bool :=
  (P.funcs.lookup f).any fun F => (callT K (key f) (entry F.params secret)).isSome

/-- The same with `n` public bytes at `off` from argument `i`. -/
def Plan.entersBut (P : Program) (K : Plan) (f : String) (secret : List Nat) (i off n : Nat) : Bool :=
  !secret.contains i && (P.funcs.lookup f).any fun F => (callT K (key f) ((entry F.params secret).set i (.ptr (.range off n)))).isSome

end NistP.Edge.Q
