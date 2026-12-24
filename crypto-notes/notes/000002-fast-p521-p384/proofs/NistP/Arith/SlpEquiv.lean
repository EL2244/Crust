import NistP.Formulas.Slp

set_option autoImplicit false
universe u
/-!
# Equality of a straight-line program with a chain of formulas

`Chain` applies formulas one after the other.  `slpEquiv` checks, by normal forms of polynomials with
coefficients modulo `m`, that a straight-line program computes the same results.  The results of each
formula are indeterminates of their own, so that degrees do not multiply along the chain; hints say how a
line of the program is expressed in them, and are checked by expanding both sides.
-/
namespace NistP

/-- A formula applied to expressions in the variables known so far; its results are new variables. -/
structure Chain where
  nIn : Nat
  apps : List (Slp × List Expr)
  outs : List Expr
  deriving Repr, DecidableEq, Inhabited

section
variable {R : Type u} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

def Chain.run (env : List R) : List (Slp × List Expr) → List R
  | [] => env
  | (f, a) :: r => Chain.run (env ++ f.eval (a.map (·.eval env))) r

def Chain.eval (t : Chain) (inp : List R) : List R :=
  t.outs.map (·.eval (Chain.run inp t.apps))
end

namespace FPoly

/-- A monomial: its variables, ascending, with repetition. -/
abbrev Mon := List Nat

def monIns (x : Nat) : Mon → Mon
  | [] => [x]
  | y :: r => bif Nat.ble x y then x :: y :: r else y :: monIns x r

def monMul : Mon → Mon → Mon
  | [], b => b
  | x :: a, b => monIns x (monMul a b)

/-- By degree, then lexicographically: 0 less, 1 equal, 2 greater. -/
def monCmp : Mon → Mon → Nat → Nat
  | [], [], acc => acc
  | [], _ :: _, _ => 0
  | _ :: _, [], _ => 2
  | x :: a, y :: b, acc =>
      monCmp a b (bif Nat.beq acc 1 then (bif Nat.beq x y then 1 else bif Nat.blt x y then 0 else 2) else acc)

abbrev Terms := List (Mon × Nat)

/-- `s :: p` plus a list, where `rest` adds `p`. -/
def addHead (m : Nat) (s : Mon × Nat) (p : Terms) (rest : Terms → Terms) : Terms → Terms
  | [] => s :: p
  | (b, d) :: q =>
      match monCmp s.1 b 1 with
      | 0 => s :: rest ((b, d) :: q)
      | 1 => bif Nat.beq ((s.2 + d) % m) 0 then rest q else (s.1, (s.2 + d) % m) :: rest q
      | _ => (b, d) :: addHead m s p rest q

def add (m : Nat) : Terms → Terms → Terms
  | [], q => q
  | s :: p, q => addHead m s p (add m p) q

def mulTerm (m : Nat) (a : Mon) (c : Nat) : Terms → Terms
  | [] => []
  | (b, d) :: q =>
      bif Nat.beq (c * d % m) 0 then mulTerm m a c q else (monMul a b, c * d % m) :: mulTerm m a c q

def mul (m : Nat) : Terms → Terms → Terms
  | [], _ => []
  | (a, c) :: p, q => add m (mulTerm m a c q) (mul m p q)

def neg (m : Nat) (p : Terms) : Terms := mulTerm m [] (m - 1) p

def const (m : Nat) (c : Int) : Terms := mulTerm m [] (c % m).toNat [([], 1)]

end FPoly

/-- Polynomials with coefficients modulo `m`. -/
structure FPoly (m : Nat) where
  t : FPoly.Terms
  deriving Repr, DecidableEq, Inhabited

namespace FPoly
variable {m : Nat}
instance : Add (FPoly m) := ⟨fun p q => ⟨add m p.t q.t⟩⟩
instance : Neg (FPoly m) := ⟨fun p => ⟨neg m p.t⟩⟩
instance : Sub (FPoly m) := ⟨fun p q => ⟨add m p.t (neg m q.t)⟩⟩
instance : Mul (FPoly m) := ⟨fun p q => ⟨mul m p.t q.t⟩⟩
instance : IntCast (FPoly m) := ⟨fun c => ⟨const m c⟩⟩

def var (i : Nat) : FPoly m := ⟨[([i], 1)]⟩

def vars (m : Nat) (from' : Nat) : Nat → List (FPoly m)
  | 0 => []
  | n + 1 => var from' :: vars m (from' + 1) n

/-- The monomial with the variables `lo ≤ v < hi` replaced by their definitions. -/
def substMon (defs : List (FPoly m)) (lo hi : Nat) (c : Nat) : Mon → Terms
  | [] => [([], c)]
  | v :: a =>
      bif Nat.ble lo v && Nat.blt v hi then mul m (defs.getD v (var v)).t (substMon defs lo hi c a)
      else mulTerm m [v] 1 (substMon defs lo hi c a)

def subst (defs : List (FPoly m)) (lo hi : Nat) : Terms → Terms
  | [] => []
  | (a, c) :: p => add m (substMon defs lo hi c a) (subst defs lo hi p)

def substs (defs : List (FPoly m)) : List (Nat × Nat) → Terms → Terms
  | [], p => p
  | (lo, hi) :: r, p => substs defs r (subst defs lo hi p)

end FPoly

open FPoly

variable {m : Nat}

def FPoly.linear : Terms → Bool
  | [] => true
  | ([], _) :: p => linear p
  | ([_], _) :: p => linear p
  | _ => false

def FPoly.monBelow (k : Nat) : Mon → Bool
  | [] => true
  | x :: a => Nat.blt x k && monBelow k a

def FPoly.below (k : Nat) : Terms → Bool
  | [] => true
  | (a, _) :: p => monBelow k a && below k p

/-- Definition number `j` uses the indeterminates below `k + j` only. -/
def FPoly.triangular (k : Nat) : List (FPoly m) → Bool
  | [] => true
  | d :: r => below k d.t && triangular (k + 1) r

/-- Runs lines on polynomials; a line that is not linear becomes a new indeterminate (its definition is added
to `ds`).  A flag reverses the choice: a line that is not linear is kept expanded, a linear one becomes an
indeterminate. -/
def cutLines (ds env : List (FPoly m)) : List Expr → List Bool → List (FPoly m) × List (FPoly m)
  | [], _ => (ds, env)
  | e :: es, fl =>
      bif fl.headD false ^^ linear (e.eval env).t then cutLines ds (env ++ [e.eval env]) es fl.tail
      else cutLines (ds ++ [e.eval env]) (env ++ [var ds.length]) es fl.tail

/-- Definitions of the indeterminates, and the variables of the chain as polynomials in them. -/
def Chain.cut (ds vs : List (FPoly m)) :
    List (Slp × List Expr) → List (List Bool) → List (FPoly m) × List (FPoly m)
  | [], _ => (ds, vs)
  | (f, a) :: r, fl =>
      match cutLines ds (a.map (·.eval vs)) f.lines (fl.headD []) with
      | (ds', env) => Chain.cut ds' (vs ++ f.outs.map fun i => env.getD i ((0 : Int) : FPoly m)) r fl.tail

/-- Another form of a polynomial, and the ranges of indeterminates whose expansion shows the equality. -/
structure EquivHint where
  form : Terms
  expand : List (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

def sameAfter (defs : List (FPoly m)) (ex : List (Nat × Nat)) (p q : FPoly m) : Bool :=
  (substs defs ex (p - q).t).isEmpty

/-- Runs the lines of the program on polynomials, applying the hints (one entry for each line). -/
def equivLines (defs : List (FPoly m)) :
    List (FPoly m) → List Expr → List (Option EquivHint) → Option (List (FPoly m))
  | env, [], _ => some env
  | env, e :: es, [] => equivLines defs (env ++ [e.eval env]) es []
  | env, e :: es, none :: hs => equivLines defs (env ++ [e.eval env]) es hs
  | env, e :: es, some h :: hs =>
      bif sameAfter defs h.expand (e.eval env) ⟨h.form⟩
      then equivLines defs (env ++ [⟨h.form⟩]) es hs else none

def equivOuts (defs vs env : List (FPoly m)) : List Nat → List Expr → List (List (Nat × Nat)) → Bool
  | [], [], _ => true
  | i :: r, e :: s, ex =>
      sameAfter defs (ex.headD []) (env.getD i ((0 : Int) : FPoly m)) (e.eval vs) && equivOuts defs vs env r s ex.tail
  | _, _, _ => false

structure EquivHints where
  keep : List (List Bool) := []
  lines : List (Option EquivHint) := []
  outs : List (List (Nat × Nat)) := []
  deriving Repr, DecidableEq, Inhabited

/-- The program `q` and the chain `t` compute the same results modulo `m`. -/
def slpEquiv (m : Nat) (q : Slp) (t : Chain) (h : EquivHints) : Bool :=
  match Chain.cut (vars m 0 q.nIn) (vars m 0 q.nIn) t.apps h.keep with
  | (defs, vs) =>
    Nat.blt 0 m && triangular q.nIn (defs.drop q.nIn) &&
    match equivLines defs (vars m 0 q.nIn) q.lines h.lines with
    | none => false
    | some env => equivOuts defs vs env q.outs t.outs h.outs

/-- The chain that applies one program to all inputs. -/
def Slp.chain (s : Slp) : Chain :=
  ⟨s.nIn, [(s, (List.range s.nIn).map .var)], (List.range s.outs.length).map fun i => .var (s.nIn + i)⟩

end NistP
