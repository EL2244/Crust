import Proof.Lanes.Slots
/-!
# The second pass

The second pass expresses anchors in the variables of the claim, as integers (`Xf`) and modulo q (`Qf`), and checks the claim's postcondition.
Anchor `k` has the name `2 k`, variable `v` the name `2 v + 1`.
-/
namespace PQ.Lanes
open Isa

/-! ## Forms modulo q: the coefficient of variable `off + i` is digit `i` of `x` in base `2^(2h)` -/

structure Qf where
  c : Nat
  off : Nat
  x : Nat
  bnd : Nat      -- no digit is larger
  n : Nat        -- the number of digits (checked where it is used)
  deriving DecidableEq, Repr, Inhabited

/-- Modulus, half the width of a digit, and the size from which digits are reduced. -/
structure Par where
  q : Nat
  h : Nat
  big : Nat
  deriving DecidableEq, Repr, Inhabited

def Qf.const (c : Nat) : Qf := ⟨c, 0, 0, 0, 0⟩
def Qf.unit (v : Nat) : Qf := ⟨0, v, 1, 1, 1⟩

def Qf.room (h n : Nat) : Nat := Nat.pow 2 (Nat.mul (Nat.mul 2 h) n)

/-- The low halves of `n` digits. -/
def halves (h n : Nat) : Nat :=
  Nat.mul (Nat.div (Nat.sub (Qf.room h n) 1) (Nat.sub (Nat.pow 2 (Nat.mul 2 h)) 1)) (Nat.sub (Nat.pow 2 h) 1)

def Qf.fold (P : Par) (a : Qf) : Qf :=
  bif Nat.ble (Nat.pow 2 (Nat.mul 2 P.h)) a.bnd || Nat.beq P.h 0 || Nat.ble (Qf.room P.h a.n) a.x then a else
  let lo := Nat.land a.x (halves P.h a.n)
  let r := Nat.mod (Nat.pow 2 P.h) P.q
  ⟨a.c, a.off, Nat.add lo (Nat.mul r (Nat.shiftRight (Nat.sub a.x lo) P.h)),
    Nat.add (Nat.pow 2 P.h) (Nat.mul r (Nat.shiftRight a.bnd P.h)), a.n⟩

def Qf.longer (a b : Nat) : Nat := bif Nat.ble a b then b else a

def Qf.norm (P : Par) (a : Qf) : Qf := bif Nat.ble P.big a.bnd then a.fold P else a

/-- `m · a + b`. -/
def Qf.mulAdd (P : Par) (m : Nat) (a b : Qf) : Qf :=
  let c := Nat.mod (Nat.add (Nat.mul m a.c) b.c) P.q
  Qf.norm P <|
  bif Nat.beq b.bnd 0 then ⟨c, a.off, Nat.mul m a.x, Nat.mul m a.bnd, a.n⟩ else
  bif Nat.beq a.bnd 0 then ⟨c, b.off, b.x, b.bnd, b.n⟩ else
  bif Nat.ble a.off b.off then
    ⟨c, a.off, Nat.add (Nat.mul m a.x) (Nat.shiftLeft b.x (Nat.mul (Nat.mul 2 P.h) (Nat.sub b.off a.off))), Nat.add (Nat.mul m a.bnd) b.bnd,
      Qf.longer a.n (Nat.add b.n (Nat.sub b.off a.off))⟩
  else
    ⟨c, b.off, Nat.add (Nat.shiftLeft (Nat.mul m a.x) (Nat.mul (Nat.mul 2 P.h) (Nat.sub a.off b.off))) b.x, Nat.add (Nat.mul m a.bnd) b.bnd,
      Qf.longer b.n (Nat.add a.n (Nat.sub a.off b.off))⟩

def Qf.isZero (P : Par) (a : Qf) : Bool :=
  let a := a.fold P
  let e := Nat.div a.x P.q
  Nat.beq (Nat.mod a.c P.q) 0 && Nat.blt a.bnd (Nat.pow 2 (Nat.mul 2 P.h)) && Nat.ble P.q (Nat.pow 2 P.h) && Nat.blt 0 P.h &&
    Nat.beq (Nat.mul P.q e) a.x && Nat.beq (Nat.land e (halves P.h a.n)) e && Nat.blt e (Qf.room P.h a.n)

/-- `a ≡ m · b`. -/
def Qf.same (P : Par) (a : Qf) (m : Nat) (b : Qf) : Bool :=
  Nat.ble m P.q && (Qf.mulAdd P (Nat.sub P.q m) b a).isZero P

def sameQ (P : Par) (a : Option Qf) (m : Nat) (b : Option Qf) : Bool :=
  match a, b with
  | some a, some b => a.same P m b
  | _, _ => false

def res (P : Par) (c : Int) : Nat := (c % Int.ofNat P.q).toNat

/-- The inverse of `2^s`, if q is odd. -/
def inv2 (P : Par) (s : Nat) : Nat := Nat.mod (Nat.pow (Nat.shiftRight (Nat.succ P.q) 1) s) P.q

/-! ## Exact forms: `(c + ts) / 2^s` over names -/

structure Xf where
  s : Nat
  c : Int
  ts : Ts
  deriving DecidableEq, Repr, Inhabited

def Xf.const (c : Int) : Xf := ⟨0, c, .nil⟩
def Xf.unit (n : Nat) : Xf := ⟨0, 0, .cons 1 n 0 0 .nil⟩

/-- `m · a + b`. -/
def Xf.mulAdd (m : Int) (a b : Xf) : Xf :=
  bif Nat.beq a.s b.s then ⟨a.s, m * a.c + b.c, (a.ts.scale m).add b.ts⟩ else
  bif Nat.ble a.s b.s then
    let m := m * p2 (Nat.sub b.s a.s)
    ⟨b.s, m * a.c + b.c, (a.ts.scale m).add b.ts⟩
  else
    let n := p2 (Nat.sub a.s b.s)
    ⟨a.s, m * a.c + n * b.c, (a.ts.scale m).add (b.ts.scale n)⟩

/-- The form over `2^s`, in lowest terms if the denominator divides it. -/
def Xf.over (a : Xf) (s : Nat) : Xf :=
  let t := Nat.add a.s s
  bif Nat.beq t 0 then a else
  bif (a.ts.low t).isNil && even a.c t then ⟨0, a.c / p2 t, a.ts.high t⟩ else ⟨t, a.c, a.ts⟩

def Xf.isZero (a : Xf) : Bool := izero a.c && a.ts.isNil
/-- `2^j` divides the form. -/
def Xf.multiple (a : Xf) (j : Nat) : Bool := even a.c (Nat.add a.s j) && (a.ts.low (Nat.add a.s j)).isNil
def Xf.same (a b : Xf) : Bool := (Xf.mulAdd (-1) a b).isZero

def unitsQ (P : Par) (i : Nat) (c : Nat) : Ts → Option Qf
  | .nil => some (.const c)
  | .cons d n _ _ r =>
    bif Nat.beq (Nat.land n 1) 1 then
      match unitsQ P i c r with
      | some a => some (Qf.mulAdd P (Nat.mod (Nat.mul (res P d) i) P.q) (.unit (Nat.shiftRight n 1)) a)
      | none => none
    else none

def invOk (P : Par) (s : Nat) : Bool := Nat.beq (Nat.mod (Nat.mul (inv2 P s) (Nat.pow 2 s)) P.q) 1

/-- The residue of a form in variables alone. -/
def Xf.toQ (P : Par) (a : Xf) : Option Qf :=
  bif invOk P a.s then unitsQ P (inv2 P a.s) (Nat.mod (Nat.mul (res P a.c) (inv2 P a.s)) P.q) a.ts else none

/-! ## The table -/

/-- The variables whose bits are set in the number lie in the range. -/
abbrev Zs := List (Int × Int × Nat)

/-- What is known of a name. `z`: it is 0 exactly if these conditions hold. -/
structure Mean where
  x : Xf
  q : Option Qf
  rg : Option (Int × Int)
  z : Option Zs
  deriving DecidableEq, Repr, Inhabited

inductive Item where
  | none
  | val (n : Nat) (m : Mean)
  | line (v : Nat) (l : Line)
  | twist (k j : Nat) (c : Int) (k' : Nat)
  | low (k j : Nat) (x : Xf)      -- modulo 2^j
  | one (k : Nat) (z : Zs)        -- 1 if the conditions hold, else 0
  deriving DecidableEq, Repr, Inhabited

inductive Tab where
  | nil
  | node (e : Item) (l r : Tab)
  deriving Repr, Inhabited

def Path.item : Path → Tab → Item
  | .here, .node e _ _ => e
  | .left p, .node _ l _ => p.item l
  | .right p, .node _ _ r => p.item r
  | _, .nil => .none

def Path.put (e : Item) : Path → Tab → Tab
  | .here, .node _ l r => .node e l r
  | .here, .nil => .node e .nil .nil
  | .left p, .node f l r => .node f (p.put e l) r
  | .left p, .nil => .node .none (p.put e .nil) .nil
  | .right p, .node f l r => .node f l (p.put e r)
  | .right p, .nil => .node .none .nil (p.put e .nil)

def Keep.thin : Keep → Tab → Tab
  | .node k a b, .node e l r => .node (bif k then e else .none) (a.thin l) (b.thin r)
  | _, _ => .nil

def nameK (k : Nat) : Nat := Nat.mul 2 k
def nameV (v : Nat) : Nat := Nat.succ (Nat.mul 2 v)

def Mean.ofKey (k : Nat) : Mean := ⟨.unit (nameK k), none, none, none⟩
def Mean.ofVar (v : Nat) : Mean := ⟨.unit (nameV v), some (.unit v), none, none⟩

def Item.mean (e : Item) (n : Nat) (d : Mean) : Mean :=
  match e with
  | .val n' m => bif Nat.beq n n' then m else d
  | _ => d

def Tab.key (T : Tab) (p : Path) (k : Nat) : Mean := (p.item T).mean (nameK k) (.ofKey k)
def Tab.var (T : Tab) (p : Path) (v : Nat) : Mean := (p.item T).mean (nameV v) (.ofVar v)

/-! Sums, with a place for each term. -/

def tsX (T : Tab) (c : Int) : Ts → List Path → Xf
  | .cons d k _ _ r, p :: ps => Xf.mulAdd d (T.key p k).x (tsX T c r ps)
  | .cons d k _ _ r, [] => Xf.mulAdd d (.unit (nameK k)) (tsX T c r [])
  | .nil, _ => .const c

def addQ (P : Par) (m : Nat) (a b : Option Qf) : Option Qf :=
  bif Nat.beq m 0 then b else
  match a, b with
  | some a, some b => some (Qf.mulAdd P m a b)
  | _, _ => none

def tsQ (P : Par) (T : Tab) (i c : Nat) : Ts → List Path → Option Qf
  | .cons d k _ _ r, p :: ps => addQ P (Nat.mod (Nat.mul (res P d) i) P.q) (T.key p k).q (tsQ P T i c r ps)
  | .cons .., [] => none
  | .nil, _ => some (.const c)

def valX (T : Tab) (v : Val) (ps : List Path) : Xf := (tsX T v.c v.ts ps).over v.s

def valQ (P : Par) (T : Tab) (v : Val) (ps : List Path) : Option Qf :=
  bif Nat.beq v.s 0 then tsQ P T 1 (res P v.c) v.ts ps else
  bif invOk P v.s then tsQ P T (inv2 P v.s) (Nat.mod (Nat.mul (res P v.c) (inv2 P v.s)) P.q) v.ts ps else none

def termsX (T : Tab) (c : Int) : List (Int × Nat) → List Path → Xf
  | t :: r, p :: ps => Xf.mulAdd t.1 (T.var p t.2).x (termsX T c r ps)
  | t :: r, [] => Xf.mulAdd t.1 (.unit (nameV t.2)) (termsX T c r [])
  | [], _ => .const c

def termsQ (P : Par) (T : Tab) (c : Nat) : List (Int × Nat) → List Path → Option Qf
  | t :: r, p :: ps => addQ P (res P t.1) (T.var p t.2).q (termsQ P T c r ps)
  | t :: r, [] => addQ P (res P t.1) (some (.unit t.2)) (termsQ P T c r [])
  | [], _ => some (.const c)

def linX (T : Tab) (a : Lin) (ps : List Path) : Xf := termsX T a.c a.terms ps
def linQ (P : Par) (T : Tab) (a : Lin) (ps : List Path) : Option Qf := termsQ P T (res P a.c) a.terms ps

/-! Conditions on variables. -/

def Zs.insert (lo hi : Int) (m : Nat) : Zs → Zs
  | [] => [(lo, hi, m)]
  | e :: r => bif ieq lo e.1 && ieq hi e.2.1 then (lo, hi, Nat.lor m e.2.2) :: r else e :: Zs.insert lo hi m r

def Zs.join : Zs → Zs → Zs
  | [], b => b
  | e :: r, b => Zs.insert e.1 e.2.1 e.2.2 (Zs.join r b)

def Zs.has (lo hi : Int) (m : Nat) : Zs → Bool
  | [] => false
  | e :: r => (ieq lo e.1 && ieq hi e.2.1 && Nat.beq m e.2.2) || Zs.has lo hi m r

def Zs.sub (b : Zs) : Zs → Bool
  | [] => true
  | e :: r => Zs.has e.1 e.2.1 e.2.2 b && Zs.sub b r

def Zs.one (v : Nat) (lo hi : Int) : Zs := [(lo, hi, Nat.shiftLeft 1 v)]

def Mean.zeros (m : Mean) : Option Zs :=
  match m.z with
  | some z => some z
  | none =>
    bif izero m.x.c then
      match m.x.ts with
      | .nil => some []
      | .cons d n _ _ r => bif r.isNil && !izero d && Nat.beq (Nat.land n 1) 1 then some (.one (Nat.shiftRight n 1) 0 0) else none
    else none

def joinZ (a b : Option Zs) : Option Zs :=
  match a, b with
  | some a, some b => some (a.join b)
  | _, _ => none

def varsZ (T : Tab) : List Nat → List Path → Option Zs
  | v :: r, p :: ps => joinZ (T.var p v).zeros (varsZ T r ps)
  | v :: r, [] => joinZ (some (.one v 0 0)) (varsZ T r [])
  | [], _ => some []

def rangesZ : List (Nat × Int × Int) → Zs
  | [] => []
  | e :: r => Zs.insert e.2.1 e.2.2 (Nat.shiftLeft 1 e.1) (rangesZ r)

def sameZ (a b : Option Zs) : Bool :=
  match a, b with
  | some a, some b => Zs.sub a b && Zs.sub b a
  | _, _ => false

/-- The value in a condition is `m` times variable `v` plus a constant, and the condition says that `v` lies in `lo .. hi`.
With `deep` the range is 0 and is replaced by the conditions under which the variable is zero. -/
structure Why where
  ps : List Path
  pv : Path
  v : Nat
  m : Int
  lo : Int
  hi : Int
  deep : Bool
  deriving Repr, Inhabited

/-- The range of `x` for `a ≤ c + m x ≤ b`, `m ≠ 0`. -/
def solve (c m a b : Int) : Int × Int :=
  bif ineg m then (-((b - c) / (-m)), (c - a) / (-m)) else (-((c - a) / m), (b - c) / m)

def condZ (T : Tab) (c : Cond) (w : Why) : Option Zs :=
  let d := T.var w.pv w.v
  let r := Xf.mulAdd (-w.m) d.x (valX T c.v w.ps)
  bif r.ts.isNil then
    bif izero w.m then (bif ile (c.lo * p2 r.s) r.c && ile r.c (c.hi * p2 r.s) then some [] else none) else
    let said := solve r.c (w.m * p2 r.s) (c.lo * p2 r.s) (c.hi * p2 r.s)
    let known := solve r.c (w.m * p2 r.s) (c.v.lo * p2 r.s) (c.v.hi * p2 r.s)
    bif ieq (imax said.1 known.1) (imax w.lo known.1) && ieq (imin said.2 known.2) (imin w.hi known.2) then
      bif w.deep then (bif izero w.lo && izero w.hi then d.zeros else none) else some (.one w.v w.lo w.hi)
    else none
  else none

def condsZ (T : Tab) : List Cond → List Why → Option Zs
  | c :: r, w :: ws => joinZ (condZ T c w) (condsZ T r ws)
  | _ :: _, [] => none
  | [], _ => some []

/-! Small functions that depend on an argument only modulo q. -/

def without (i : Nat) : List (Int × Nat) → Bool
  | [] => true
  | t :: r => !Nat.beq t.2 i && without i r

def Step.blind (q i : Nat) : Step → Bool
  | .lin a | .div a _ | .pick a _ => without i a.terms
  | .mod a d => Nat.beq d q || without i a.terms
  | .lt a b | .mul a b | .shr a b => without i a.terms && without i b.terms
  | .ite c a b | .bit _ _ c a b => without i c.terms && without i a.terms && without i b.terms

def periodic (q i : Nat) : List Step → Bool
  | [] => false
  | [s] => s.blind q i
  | s :: r => s.blind q i && periodic q i r

/-- How an argument is matched: the places of its terms, of the variable and of its line, and whether residues are compared. -/
structure Arg where
  ps : List Path
  pv : Path
  pl : Path
  residue : Bool
  deriving Repr, Inhabited

/-- The residue of `x` is variable `v`. -/
def isRed (P : Par) (T : Tab) (x : Option Qf) (v : Nat) (pv : Path) : Item → Bool
  | .line v' (.red t) => Nat.beq v v' && sameQ P x 1 (T.var pv t).q
  | _ => false

def argOk (P : Par) (T : Tab) (g : List Step) (k : Val × Nat) (v : Nat) (a : Arg) (i : Nat) : Bool :=
  bif a.residue then (Nat.beq k.2 0 || Nat.beq k.2 P.q) && periodic P.q i g && sameQ P (valQ P T k.1 a.ps) 1 (T.var a.pv v).q else
  bif Nat.beq k.2 0 then (valX T k.1 a.ps).same (T.var a.pv v).x else
  Nat.beq k.2 P.q && isRed P T (valQ P T k.1 a.ps) v a.pv (a.pl.item T)

def argsOk (P : Par) (T : Tab) (g : List Step) : List (Val × Nat) → List Nat → List Arg → Nat → Bool
  | k :: ks, v :: vs, a :: as, i => argOk P T g k v a i && argsOk P T g ks vs as (Nat.succ i)
  | [], [], _, _ => true
  | _, _, _, _ => false

/-! Fields of results. -/

def Field.fits (f : Field) : Bool := Nat.ble (Nat.add f.lo f.len) 64
def Field.key (f : Field) (n : Nat) : Nat := PQ.Lanes.key n f.lo f.len f.signed

def outMean (P : Par) (T : Tab) (outs : List Atom) (f : Field) (p : Path) : Option Mean :=
  match outs.getD f.word (.c 0) with
  | .c w => let v := bits w.toNat f.lo f.len f.signed; some ⟨.const v, some (.const (res P v)), some (v, v), none⟩
  | .n i => bif f.fits then some (T.key p (f.key i)) else none

def fieldsX (P : Par) (T : Tab) (outs : List Atom) (a : Xf) : List (Int × Field) → List Path → Option Xf
  | t :: r, p :: ps =>
    match outMean P T outs t.2 p, fieldsX P T outs a r ps with
    | some m, some b => some (Xf.mulAdd t.1 m.x b)
    | _, _ => none
  | _ :: _, [] => none
  | [], _ => some a

def isKey (outs : List Atom) (f : Field) (k : Nat) : Bool :=
  match outs.getD f.word (.c 0) with
  | .n i => f.fits && Nat.beq (f.key i) k
  | .c _ => false

def inRange (r : Option (Int × Int)) (lo hi : Int) : Bool :=
  match r with
  | some r => ile lo r.1 && ile r.2 hi
  | none => false

def onOut (m : Option Mean) (f : Mean → Bool) : Bool :=
  match m with
  | some m => f m
  | none => false

/-- `p` is the place of the field, `ps` those of the fields of a sum, `vs` those of the variables. -/
def postOk (P : Par) (T : Tab) (outs : List Atom) (p : Path) (ps vs : List Path) : Fact → Bool
  | .range f lo hi => onOut (outMean P T outs f p) fun m => inRange m.rg lo hi
  | .is f v => onOut (outMean P T outs f p) fun m => m.x.same (linX T ⟨0, [(1, v)]⟩ vs)
  | .cong f a => onOut (outMean P T outs f p) fun m => sameQ P m.q 1 (linQ P T a vs)
  | .twist f j c g =>
    match p.item T with
    | .twist k j' c' k' => Nat.beq j j' && ieq c c' && isKey outs f k && isKey outs g k'
    | _ => false
  | .same fs a =>
    match fieldsX P T outs (Xf.mulAdd (-1) (linX T a vs) (.const 0)) fs ps with
    | some d => d.isZero
    | none => false
  | .zero f l => onOut (outMean P T outs f p) fun m => sameZ m.zeros (varsZ T l vs)
  | .within f l => onOut (outMean P T outs f p) fun m => sameZ m.zeros (some (rangesZ l))
  | .wraps f j a =>
    match p.item T with
    | .low k j' x => Nat.ble j j' && isKey outs f k && (Xf.mulAdd (-1) (linX T a vs) x).multiple j
    | _ => onOut (outMean P T outs f p) fun m => (Xf.mulAdd (-1) (linX T a vs) m.x).multiple j

/-! ## Commands -/

inductive Act where
  | skipLine | skipPre | skipFound
  | line (dst : Path)                                   -- keeps the line as it is
  | define (ps : List Path) (x q : Bool) (dst : Path)   -- the forms of a line lin, red or any; the line stays next
  | pre (ps : List Path) (dst : Path)
  | val (p : Path) (ps : List Path) (x q : Bool) (dst : Path)
  | mul (pl pa pb : Path) (psa psb : List Path) (ma mb : Nat) (swap : Bool) (dst : Path)
  | fn (p pl pv : Path) (args : List Arg) (j : Nat) (dst : Path)
  | res (p : Path) (ps : List Path) (j : Nat) (dst : Path)
  | low (ps : List Path) (dst : Path)
  | zero (p : Path) (ws : List Why) (dst : Path)
  | one (ws : List Why) (dst : Path)
  | twist (dst : Path)
  | nameQ (p : Path) (k : Nat) (pv : Path) (v m : Nat)          -- the anchor is m times the variable, modulo q
  | nameX (p : Path) (k : Nat) (pv : Path) (v : Nat) (m : Int)  -- m times the variable, up to a constant
  | nameRed (p : Path) (k : Nat) (pl pv : Path)                 -- the residue that the line names
  | nameAny (p : Path) (k : Nat) (pl : Path) (ps : List Path)   -- the verdict that the line names, or its negative
  | nameOne (p pl : Path) (ps : List Path) (dst : Path)         -- 1 minus the verdict
  | flip (p : Path) (k : Nat) (po : Path) (d : Int)             -- the anchor is d (1 - b), with b known by Item.one
  | solve (p p' : Path) (k t : Nat) (neg : Bool) (j : Nat) (dst : Path)  -- two forms of anchor k give one of anchor t
  | field (n lo len : Nat) (pa pb dst : Path)   -- a field as the difference of two low parts of its node
  | unfold (pl : Path) (ps : List Path) (dst : Path)   -- the next line is a form in the arguments and in the function of another line
  | post (p : Path) (ps vs : List Path)
  | keep (k : Keep)
  deriving Repr, Inhabited

structure Two where
  T : Tab
  v : Nat                 -- the variable that the next line defines
  lines : List Line
  pre : List Fact
  found : List Found
  post : List Fact
  deriving Repr, Inhabited

structure Ctx where
  P : Par
  small : List (List Step)
  nIn : Nat
  outs : List Atom
  deriving Repr, Inhabited

def defined (P : Par) (T : Tab) (v : Nat) (ps : List Path) (x q : Bool) : Line → Mean
  | .lin a _ _ => ⟨bif x then linX T a ps else .unit (nameV v), bif q then linQ P T a ps else none, none, none⟩
  | .red a => ⟨.unit (nameV v), linQ P T ⟨0, [(1, a)]⟩ ps, none, none⟩
  | .any l => ⟨.unit (nameV v), none, none, varsZ T l ps⟩
  | _ => .ofVar v

def given (X : Ctx) (T : Tab) (ps : List Path) : Fact → Item
  | .is f v => bif f.fits && Nat.blt f.word X.nIn then
      .val (nameK (f.key f.word)) ⟨linX T ⟨0, [(1, v)]⟩ ps, linQ X.P T ⟨0, [(1, v)]⟩ ps, none, none⟩ else .none
  | .cong f a => bif f.fits && Nat.blt f.word X.nIn then
      .val (nameK (f.key f.word)) ⟨.unit (nameK (f.key f.word)), linQ X.P T a ps, none, none⟩ else .none
  | _ => .none

def productItem (P : Par) (T : Tab) (k : Nat) (qa qb : Option Qf) (pa pb : Path) (ma mb : Nat) : Item → Item
  | .line v (.mul a b) =>
    bif sameQ P qa ma (T.var pa a).q && sameQ P qb mb (T.var pb b).q then
      .val (nameK k) ⟨.unit (nameK k), some (Qf.mulAdd P (Nat.mod (Nat.mul ma mb) P.q) (.unit v) (.const 0)), none, none⟩
    else .none
  | _ => .none

/-- The anchor is `x` modulo `m`. -/
def modulo (P : Par) (a : Mean) (k m j : Nat) (x : Xf) (q : Option Qf) : Item :=
  bif Nat.beq m 0 then .val (nameK k) ⟨x, q, a.rg, a.z⟩ else
  bif Nat.beq (Nat.mod m P.q) 0 then .val (nameK k) ⟨a.x, q, a.rg, a.z⟩ else
  bif Nat.beq m (Nat.pow 2 j) then .low k j x else .none

def appliedItem (X : Ctx) (T : Tab) (a : Mean) (k m j : Nat) (c d : Int) (g : Nat) (ks : List (Val × Nat)) (args : List Arg) (pv : Path) :
    Item → Item
  | .line v (.fn g' vs) =>
    bif Nat.beq g g' && argsOk X.P T (X.small.getD g []) ks vs args 0 then
      let x := Xf.mulAdd d (T.var pv v).x (.const c)
      modulo X.P a k m j x (x.toQ X.P)
    else .none
  | _ => .none

def namedQ (P : Par) (a : Mean) (k : Nat) (d : Mean) (v m : Nat) : Item :=
  bif sameQ P a.q m d.q then .val (nameK k) ⟨a.x, some (Qf.mulAdd P m (.unit v) (.const 0)), a.rg, a.z⟩ else .none

def namedX (P : Par) (a : Mean) (k : Nat) (d : Mean) (v : Nat) (m : Int) : Item :=
  let r := Xf.mulAdd (-m) d.x a.x
  bif r.ts.isNil then
    let x := (Xf.mulAdd m (.unit (nameV v)) r).over 0
    .val (nameK k) ⟨x, x.toQ P, a.rg, a.z⟩
  else .none

def namedRed (P : Par) (T : Tab) (a : Mean) (k : Nat) (pv : Path) : Item → Item
  | .line v (.red t) =>
    bif inRange a.rg 0 (Int.ofNat P.q - 1) && sameQ P a.q 1 (T.var pv t).q then .val (nameK k) ⟨.unit (nameV v), a.q, a.rg, none⟩ else .none
  | _ => .none

def namedAny (P : Par) (T : Tab) (a : Mean) (k : Nat) (ps : List Path) : Item → Item
  | .line v (.any l) =>
    bif sameZ a.z (varsZ T l ps) then
      bif inRange a.rg 0 1 then .val (nameK k) ⟨.unit (nameV v), some (.unit v), a.rg, a.z⟩ else
      bif inRange a.rg (-1) 0 then
        let x : Xf := ⟨0, 0, .cons (-1) (nameV v) 0 0 .nil⟩
        .val (nameK k) ⟨x, x.toQ P, a.rg, a.z⟩
      else .none
    else .none
  | _ => .none

def namedOne (P : Par) (T : Tab) (ps : List Path) : Item → Item → Item
  | .one k z, .line v (.any l) =>
    bif sameZ (some z) (varsZ T l ps) then
      let x : Xf := ⟨0, 1, .cons (-1) (nameV v) 0 0 .nil⟩
      .val (nameK k) ⟨x, x.toQ P, some (0, 1), none⟩
    else .none
  | _, _ => .none

def flipped (a : Mean) (k : Nat) (d : Int) : Item → Item
  | .one k' z =>
    bif !izero d && a.x.same ⟨0, d, .cons (-d) (nameK k') 0 0 .nil⟩ then .val (nameK k) ⟨a.x, a.q, a.rg, some z⟩ else .none
  | _ => .none

/-- From `a = b`, in which anchor `t` has the coefficient `± 2^j`. -/
def solved (a b : Xf) (t : Nat) (neg : Bool) (j : Nat) : Item :=
  let d := Xf.mulAdd (-1) b a
  let r := Xf.mulAdd (bif neg then 1 else -1) ⟨0, d.c, d.ts⟩ ⟨0, 0, .cons (p2 j) (nameK t) 0 0 .nil⟩
  .val (nameK t) ⟨r.over j, none, none, none⟩

def fieldItem (T : Tab) (n lo len : Nat) (pa pb : Path) : Item :=
  bif Nat.ble (Nat.add lo len) 64 then
    .val (nameK (key n lo len false))
      ⟨(Xf.mulAdd (-1) (T.key pb (key n 0 lo false)).x (T.key pa (key n 0 (Nat.add lo len) false)).x).over lo, none, none, none⟩
  else .none

/-- The terms of a last step, with arguments and the step before (number `last`) as variables. -/
def lastTerms (vs : List Nat) (last u : Nat) : List (Int × Nat) → Option (List (Int × Nat))
  | [] => some []
  | t :: r =>
    match (bif Nat.beq t.2 last then some u else vs[t.2]?), lastTerms vs last u r with
    | some v, some l => some ((t.1, v) :: l)
    | _, _ => none

def unfolded (X : Ctx) (T : Tab) (v : Nat) (ps : List Path) : Line → Item → Item
  | .fn g vs, .line u (.fn g' vs') =>
    match (X.small.getD g []).getLast?, X.small.getD g' [] with
    | some (.lin a), s :: r =>
      match lastTerms vs (Nat.add vs.length r.length) u a.terms with
      | some l =>
        bif decide (vs = vs') && decide (X.small.getD g [] = s :: r ++ [.lin a]) then
          .val (nameV v) ⟨linX T ⟨a.c, l⟩ ps, linQ X.P T ⟨a.c, l⟩ ps, none, none⟩ else .none
      | none => .none
    | _, _ => .none
  | _, _ => .none

def oneItem (k : Nat) : Option Zs → Item
  | some z => .one k z
  | none => .none

def foundItem (X : Ctx) (T : Tab) : Act → Found → Option (Item × Path)
  | .val p ps x q dst, .val k v =>
    some (.val (nameK k) ⟨bif x then valX T v ps else .unit (nameK k), bif q then valQ X.P T v ps else none, some (v.lo, v.hi), (T.key p k).z⟩, dst)
  | .mul pl pa pb psa psb ma mb swap dst, .mul k a b =>
    some (bif swap then productItem X.P T k (valQ X.P T b psb) (valQ X.P T a psa) pa pb ma mb (pl.item T)
      else productItem X.P T k (valQ X.P T a psa) (valQ X.P T b psb) pa pb ma mb (pl.item T), dst)
  | .fn p pl pv args j dst, .fn k m c d g ks => some (appliedItem X T (T.key p k) k m j c d g ks args pv (pl.item T), dst)
  | .res p ps j dst, .res k m v => some (modulo X.P (T.key p k) k m j (valX T v ps) (valQ X.P T v ps), dst)
  | .low ps dst, .low k j v => some (.low k j (valX T v ps), dst)
  | .zero p ws dst, .zero k cs =>
    let a := T.key p k
    some (.val (nameK k) ⟨a.x, a.q, bif Nat.beq (Nat.mod k 256) 2 then some (0, 1) else a.rg, condsZ T cs ws⟩, dst)
  | .one ws dst, .one k cs => some (oneItem k (condsZ T cs ws), dst)
  | .twist dst, .twist k j c k' => some (.twist k j c k', dst)
  | _, _ => none

def onFound (X : Ctx) (a : Act) (S : Two) : Option Two :=
  match S.found with
  | f :: r =>
    match foundItem X S.T a f with
    | some e => some ⟨e.2.put e.1 S.T, S.v, S.lines, S.pre, r, S.post⟩
    | none => none
  | [] => none

def Two.put (S : Two) (p : Path) (e : Item) : Option Two := some ⟨p.put e S.T, S.v, S.lines, S.pre, S.found, S.post⟩

def act (X : Ctx) (a : Act) (S : Two) : Option Two :=
  match a with
  | .skipLine => match S.lines with
    | _ :: r => some ⟨S.T, Nat.succ S.v, r, S.pre, S.found, S.post⟩
    | [] => none
  | .skipPre => match S.pre with
    | _ :: r => some ⟨S.T, S.v, S.lines, r, S.found, S.post⟩
    | [] => none
  | .skipFound => match S.found with
    | _ :: r => some ⟨S.T, S.v, S.lines, S.pre, r, S.post⟩
    | [] => none
  | .line dst => match S.lines with
    | l :: r => some ⟨dst.put (.line S.v l) S.T, Nat.succ S.v, r, S.pre, S.found, S.post⟩
    | [] => none
  | .define ps x q dst => match S.lines with
    | l :: _ => S.put dst (.val (nameV S.v) (defined X.P S.T S.v ps x q l))
    | [] => none
  | .pre ps dst => match S.pre with
    | f :: r => some ⟨dst.put (given X S.T ps f) S.T, S.v, S.lines, r, S.found, S.post⟩
    | [] => none
  | .nameQ p k pv v m => S.put p (namedQ X.P (S.T.key p k) k (S.T.var pv v) v m)
  | .nameX p k pv v m => S.put p (namedX X.P (S.T.key p k) k (S.T.var pv v) v m)
  | .nameRed p k pl pv => S.put p (namedRed X.P S.T (S.T.key p k) k pv (pl.item S.T))
  | .nameAny p k pl ps => S.put p (namedAny X.P S.T (S.T.key p k) k ps (pl.item S.T))
  | .nameOne p pl ps dst => S.put dst (namedOne X.P S.T ps (p.item S.T) (pl.item S.T))
  | .flip p k po d => S.put p (flipped (S.T.key p k) k d (po.item S.T))
  | .solve p p' k t neg j dst => S.put dst (solved (S.T.key p k).x (S.T.key p' k).x t neg j)
  | .field n lo len pa pb dst => S.put dst (fieldItem S.T n lo len pa pb)
  | .unfold pl ps dst => match S.lines with
    | l :: _ => S.put dst (unfolded X S.T S.v ps l (pl.item S.T))
    | [] => none
  | .post p ps vs => match S.post with
    | f :: r => bif postOk X.P S.T X.outs p ps vs f then some ⟨S.T, S.v, S.lines, S.pre, S.found, r⟩ else none
    | [] => none
  | .keep k => some ⟨k.thin S.T, S.v, S.lines, S.pre, S.found, S.post⟩
  | a => onFound X a S

def acts (X : Ctx) : List Act → Two → Option Two
  | [], S => some S
  | a :: r, S =>
    match act X a S with
    | some S => acts X r S
    | none => none

end PQ.Lanes
