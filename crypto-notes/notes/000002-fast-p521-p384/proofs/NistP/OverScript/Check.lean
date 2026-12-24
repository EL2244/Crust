import NistP.Arith.SlpEquiv
import NistP.Scalar.Schedule
/-!
# Scripts of chords and tangents

A long straight-line program that adds points over common denominators is proved by a *script*: a list of
applications of the rules of `NistP.Formulas.Over`, whose side conditions are identities of polynomials modulo
`p` in the variables of the program.  This file has the checker (Lean's core only).
-/
namespace NistP.OverScript
open FPoly Sched

/-- An expression with its variables given by a function. -/
def ev {R : Type u} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R] (g : Nat → R) : Expr → R
  | .var i => g i
  | .const c => (c : R)
  | .add a b => ev g a + ev g b
  | .sub a b => ev g a - ev g b
  | .neg a => - ev g a
  | .smul c a => (c : R) * ev g a
  | .mul a b => ev g a * ev g b
  | .sq a => ev g a * ev g a

def rename (g : Nat → Expr) : Expr → Expr
  | .var i => g i
  | .const c => .const c
  | .add a b => .add (rename g a) (rename g b)
  | .sub a b => .sub (rename g a) (rename g b)
  | .neg a => .neg (rename g a)
  | .smul c a => .smul c (rename g a)
  | .mul a b => .mul (rename g a) (rename g b)
  | .sq a => .sq (rename g a)

/-- Facts about numbered field elements and numbered points. -/
inductive Fact where
  | over (l : Lin) (f x n : Expr)   -- the point l is (x / f^2, n / (2 f^3))
  | nz (e : Expr)                   -- e is not zero
  | zero (e : Expr)                 -- e is zero
  | pnz (l : Lin)                   -- the point l is not the point at infinity
  deriving Repr, DecidableEq, Inhabited

def Fact.rename (g : Nat → Expr) : Fact → Fact
  | .over l f x n => .over l (OverScript.rename g f) (OverScript.rename g x) (OverScript.rename g n)
  | .nz e => .nz (OverScript.rename g e)
  | .zero e => .zero (OverScript.rename g e)
  | .pnz l => .pnz l

/-! ## Combinations of points -/

def linIns (c : Int) (i : Nat) : Lin → Lin
  | [] => [(c, i)]
  | (d, j) :: r => bif Nat.beq i j then (c + d, j) :: r else (d, j) :: linIns c i r

/-- `acc + c l` -/
def linAdd (c : Int) : Lin → Lin → Lin
  | [], acc => acc
  | (d, i) :: r, acc => linAdd c r (linIns (c * d) i acc)

def linZero (n : Nat) (l : Lin) : Bool := l.all fun t => t.1 % n == 0

/-- `c a = d b` in a group of exponent `n` -/
def linSame (n : Nat) (c : Int) (a : Lin) (d : Int) (b : Lin) : Bool :=
  linZero n (linAdd (-d) b (linAdd c a []))

/-! ## The checker -/

/-- How an identity is shown: multiples of zeros to subtract, then ranges of variables to expand, in order. -/
structure Hint where
  cof : List (Expr × Nat) := []
  ex : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- `d l = c l'` for the fact number `i`, `l' ≠ 0`, with `c` not a multiple of the order. -/
structure PHint where
  i : Nat
  c : Int
  d : Int := 1
  deriving Repr, DecidableEq, Inhabited

inductive Cmd where
  /-- the sum of the points of facts i, j at the scale f' = f t (fact k: f' is not zero; fact d: the difference of the
  x-coordinates is not zero); M is twice the slope times f'.  Also the tangent's numerator at the sum. -/
  | chord (i j k d : Nat) (t M x n : Expr) (hs : List Hint)
  /-- the double (fact d: the y-coordinate is not zero) -/
  | tangent (i k d : Nat) (t M x n : Expr) (hs : List Hint)
  /-- the same point at the scale divided by t (fact k: t is not zero) -/
  | lower (i k : Nat) (f x n : Expr) (hs : List Hint)
  /-- the same point (as the combination l; negated if neg) over t times the scale -/
  | lift (i : Nat) (neg : Bool) (l : Lin) (t f x n : Expr) (hs : List Hint)
  /-- the difference of the x-coordinates is not zero; k: the scale is not zero -/
  | nzDiff (i j k : Nat) (p q : PHint) (hs : List Hint)
  /-- the y-coordinate is not zero -/
  | nzOrd (i k : Nat) (p : PHint) (h : Hint)
  /-- e times cof is c times a product of non-zero values -/
  | nz (e cof : Expr) (c : Int) (is : List Nat) (h : Hint)
  /-- e times c and a product of non-zero values is zero -/
  | zero (e : Expr) (c : Int) (is : List Nat) (h : Hint)
  /-- the equation of the curve -/
  | eqn (i : Nat)
  | pnz (l : Lin) (p : PHint)
  deriving Repr, DecidableEq, Inhabited

structure Ctx (m : Nat) where
  n : Nat
  a : Int
  b : Int
  defs : List (FPoly m)

variable {m : Nat}

def poly (e : Expr) : FPoly m := ev var e

/-- Facts are kept newest first; `len` is their number. -/
def get (fs : List Fact) (len i : Nat) : Option Fact := bif Nat.blt i len then fs[len - 1 - i]? else none

def subZeros (fs : List Fact) (len : Nat) : List (Expr × Nat) → Expr → Option Expr
  | [], e => some e
  | (c, i) :: r, e =>
    match get fs len i with
    | some (.zero z) => subZeros fs len r (.sub e (.mul c z))
    | _ => none

def isZero (cx : Ctx m) (fs : List Fact) (len : Nat) (e : Expr) (h : Hint) : Bool :=
  match subZeros fs len h.cof e with
  | some e' => (substs cx.defs h.ex (poly e' : FPoly m).t).isEmpty
  | none => false

def allSame (cx : Ctx m) (fs : List Fact) (len : Nat) : List (Expr × Expr) → List Hint → Bool
  | [], _ => true
  | (a, b) :: r, hs => isZero cx fs len (.sub a b) (hs.headD {}) && allSame cx fs len r hs.tail

def prodNz (fs : List Fact) (len : Nat) : List Nat → Expr → Option Expr
  | [], e => some e
  | i :: r, e =>
    match get fs len i with
    | some (.nz z) => prodNz fs len r (.mul e z)
    | _ => none

def pointNz (n : Nat) (fs : List Fact) (len : Nat) (l : Lin) (p : PHint) : Bool :=
  match get fs len p.i with
  | some (.pnz l') => !(p.c % n == 0) && linSame n p.d l p.c l'
  | _ => false

def cube (e : Expr) : Expr := .mul (.sq e) e

/-- Twice the numerator of the tangent's slope. -/
def numer (a : Int) (f x : Expr) : Expr := .smul 2 (.add (.smul 3 (.sq x)) (.smul a (.sq (.sq f))))

/-- The facts that a command adds, newest first. -/
def step (cx : Ctx m) (fs : List Fact) (len : Nat) : Cmd → Option (List Fact)
  | .chord i j k d t M x n hs =>
    match get fs len i, get fs len j, get fs len k, get fs len d with
    | some (.over l₁ f x₁ n₁), some (.over l₂ f₂ x₂ n₂), some (.nz f'), some (.nz δ) =>
      bif allSame cx fs len [(f₂, f), (f', .mul f t), (δ, .sub x₁ x₂), (.mul M δ, .mul (.sub n₁ n₂) t),
          (.smul 4 x, .sub (.sq M) (.smul 4 (.mul (.add x₁ x₂) (.sq t)))),
          (n, .sub (.mul M (.sub (.mul x₁ (.sq t)) x)) (.mul n₁ (cube t)))] hs then
        some [.zero (.sub (numer cx.a f' x)
            (.sub (.smul 2 (.mul (.sub x (.mul x₁ (.sq t))) (.sub x (.mul x₂ (.sq t))))) (.mul M n))),
          .over (linAdd 1 l₂ l₁) f' x n]
      else none
    | _, _, _, _ => none
  | .tangent i k d t M x n hs =>
    match get fs len i, get fs len k, get fs len d with
    | some (.over l₁ f x₁ n₁), some (.nz f'), some (.nz δ) =>
      bif allSame cx fs len [(f', .mul f t), (δ, n₁), (.mul M n₁, .mul (numer cx.a f x₁) t),
          (.smul 4 x, .sub (.sq M) (.smul 8 (.mul x₁ (.sq t)))),
          (n, .sub (.mul M (.sub (.mul x₁ (.sq t)) x)) (.mul n₁ (cube t)))] hs then
        some [.zero (.sub (numer cx.a f' x) (.sub (.smul 2 (.sq (.sub x (.mul x₁ (.sq t))))) (.mul M n))),
          .over (linAdd 1 l₁ l₁) f' x n]
      else none
    | _, _, _ => none
  | .lower i k f x n hs =>
    match get fs len i, get fs len k with
    | some (.over l f₁ x₁ n₁), some (.nz t) =>
      bif allSame cx fs len [(f₁, .mul f t), (x₁, .mul x (.sq t)), (n₁, .mul n (cube t))] hs then
        some [.over l f x n]
      else none
    | _, _ => none
  | .lift i neg l t f x n hs =>
    match get fs len i with
    | some (.over l₁ f₁ x₁ n₁) =>
      bif linSame cx.n 1 l (bif neg then -1 else 1) l₁ &&
          allSame cx fs len [(f, .mul f₁ t), (x, .mul x₁ (.sq t)),
            (n, .mul (bif neg then .neg n₁ else n₁) (cube t))] hs then
        some [.over l f x n]
      else none
    | _ => none
  | .nzDiff i j k p q hs =>
    match get fs len i, get fs len j, get fs len k with
    | some (.over l₁ f x₁ _), some (.over l₂ f₂ x₂ _), some (.nz f') =>
      bif allSame cx fs len [(f₂, f), (f', f)] hs && pointNz cx.n fs len (linAdd (-1) l₂ l₁) p &&
          pointNz cx.n fs len (linAdd 1 l₂ l₁) q then some [.nz (.sub x₁ x₂)] else none
    | _, _, _ => none
  | .nzOrd i k p h =>
    match get fs len i, get fs len k with
    | some (.over l f _ n), some (.nz f') =>
      bif allSame cx fs len [(f', f)] [h] && pointNz cx.n fs len (linAdd 1 l l) p then some [.nz n] else none
    | _, _ => none
  | .nz e cof c is h =>
    match prodNz fs len is (.const c) with
    | some z => bif !(c % m == 0) && isZero cx fs len (.sub (.mul e cof) z) h then some [.nz e] else none
    | none => none
  | .zero e c is h =>
    match prodNz fs len is (.const c) with
    | some z => bif !(c % m == 0) && isZero cx fs len (.mul e z) h then some [.zero e] else none
    | none => none
  | .eqn i =>
    match get fs len i with
    | some (.over _ f x n) =>
      some [.zero (.sub (.sq n) (.smul 4 (.add (.add (cube x) (.smul cx.a (.mul (.sq (.sq f)) x)))
        (.smul cx.b (.sq (cube f))))))]
    | _ => none
  | .pnz l p => bif pointNz cx.n fs len l p then some [.pnz l] else none

def run (cx : Ctx m) : List Cmd → List Fact → Nat → Option (List Fact)
  | [], fs, _ => some fs
  | c :: r, fs, len =>
    match step cx fs len c with
    | some new => run cx r (new ++ fs) (len + new.length)
    | none => none

def Fact.follows (n : Nat) : Fact → Fact → Bool
  | .over l f x y, .over l' f' x' y' => f == f' && x == x' && y == y' && linSame n 1 l 1 l'
  | c, f => c == f

/-- The program `s`, extended by the lines `ghost`: from the facts `given` about its inputs the script derives the facts
`claims`, which speak of its results followed by the variables `more`. -/
def check (m n : Nat) (a b : Int) (s : Slp) (ghost : List Expr) (more : List Nat) (given claims : List Fact)
    (script : List Cmd) : Bool :=
  let ds : List (FPoly m) := (s.lines ++ ghost).map poly
  Nat.blt 0 m && triangular s.nIn ds && s.outs.all (fun i => Nat.blt i (s.nIn + s.lines.length)) &&
  match run ⟨n, a, b, vars m 0 s.nIn ++ ds⟩ script
      (given.reverse.map (·.rename fun i => bif Nat.blt i s.nIn then .var i else .const 0)) given.length with
  | some fs => claims.all fun c =>
      fs.any (Fact.follows n (c.rename fun i => match (s.outs ++ more)[i]? with | some v => .var v | none => .const 0))
  | none => false

/-! ## A chain of programs as one program -/

def flatApps : List (Slp × List Expr) → List Expr → Nat → List Expr → Option (List Expr × Nat × List Expr)
  | [], vs, len, ls => some (vs, len, ls)
  | (f, a) :: r, vs, len, ls =>
    let k := a.length + f.lines.length
    bif f.outs.all (fun o => Nat.blt o k) then
      flatApps r (vs ++ f.outs.map fun o => .var (len + o)) (len + k)
        (ls ++ (a.map (rename fun i => vs.getD i (.const 0)) ++ f.lines.map (rename fun i => .var (len + i))))
    else none

def flat (t : Chain) : Option Slp :=
  (flatApps t.apps ((List.range t.nIn).map .var) t.nIn []).map fun r =>
    ⟨t.nIn, r.2.2 ++ t.outs.map (rename fun i => r.1.getD i (.const 0)), List.range' r.2.1 t.outs.length⟩

def checkChain (m n : Nat) (a b : Int) (t : Chain) (ghost : List Expr) (more : List Nat) (given claims : List Fact)
    (script : List Cmd) : Bool :=
  match flat t with
  | some s => check m n a b s ghost more given claims script
  | none => false

/-! ## What a safe schedule says -/

def linExpand (regs : List Lin) : Lin → Lin → Lin
  | [], acc => acc
  | (c, i) :: r, acc => linExpand regs r (linAdd c (regs.getD i []) acc)

def stepLin (regs : List Lin) : Step → Lin
  | .look .. => [(1, regs.length)]
  | s => linExpand regs s.out []

/-- The registers in terms of those that are look-ups, and the combinations that do not vanish. -/
def schedLins : List Step → List Lin → List Lin → List Lin × List Lin
  | [], regs, nz => (regs, nz)
  | s :: r, regs, nz =>
    schedLins r (regs ++ [stepLin regs s])
      ((bif s.mayVanish then [] else [stepLin regs s]) ++ s.forbid.map (linExpand regs · []) ++ nz)

/-- The combinations of looked-up points that are not zero if the schedule is safe. -/
def schedNz (S : Schedule) : List Fact := (schedLins S.steps [] []).2.map .pnz

/-- Register `i` as a combination of looked-up points. -/
def schedReg (S : Schedule) (i : Nat) : Lin := (schedLins S.steps [] []).1.getD i []

/-- The coordinates (x, signed y) that the look-ups of a schedule pick from tables of coordinates. -/
def picks {R : Type u} [Neg R] (Tx Ty : Nat → Nat → R) (x : Nat) : List Step → List R
  | [] => []
  | .look tab top low :: r =>
    Tx tab (index x (top.eval x) low) ::
      (if top.eval x then Ty tab (index x (top.eval x) low) else -Ty tab (index x (top.eval x) low)) :: picks Tx Ty x r
  | _ :: r => picks Tx Ty x r

/-- The picked coordinates are the variables `q, q + 1, ..`; they stand for the registers' points at the scale `f`. -/
def lookFacts (f : Expr) : List Step → Nat → Nat → List Fact
  | [], _, _ => []
  | .look .. :: r, i, q => .over [(1, i)] f (.var q) (.smul 2 (.var (q + 1))) :: lookFacts f r (i + 1) (q + 2)
  | _ :: r, i, q => lookFacts f r (i + 1) q

end NistP.OverScript
