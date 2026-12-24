import NistP.Edge.Core
import NistP.SmallBase.Check.Model
import Isa.Sym.Trie
import Isa.Found
/-!
# Polynomials and terms in unknowns

Proofs: `Trace/Poly.lean`, `Trace/Tie.lean`.  An element is a sum of monomials in atoms; a sum that is multiplied becomes an atom.
So the order and grouping of products, small factors and the places of values do not matter.
-/
namespace NistP.SmallBase.Trace

/-- Data: terms, and lists of terms. -/
inductive DT where
  | inp (h : Nat) | num (n : Nat) | get (atom : Nat) | call (f : String) (j : Nat) (args : DT) | nil | cons (a r : DT)
  deriving DecidableEq, Repr, Inhabited

abbrev Mono := List (Nat × Nat)
abbrev Poly := List (Int × Mono)

inductive Atom where
  | poly (p : Poly) | cast (d : DT)
  deriving DecidableEq, Inhabited

def Mono.mul : Mono → Mono → Mono
  | [], n => n
  | m, [] => m
  | a :: m, b :: n =>
    if a.1 = b.1 then (a.1, a.2 + b.2) :: Mono.mul m n else if a.1 < b.1 then a :: Mono.mul m (b :: n) else b :: Mono.mul (a :: m) n
termination_by m n => m.length + n.length

/-- The same by recursors, for the kernel. -/
noncomputable def Mono.mul.k (m : Mono) : Mono → Mono :=
  List.rec id (fun a m ih n => List.rec (a :: m) (fun b n jh =>
    if a.1 = b.1 then (a.1, a.2 + b.2) :: ih n else if a.1 < b.1 then a :: ih (b :: n) else b :: jh) n) m
theorem Mono.mul.k_eq : Mono.mul.k = Mono.mul := by
  funext m
  induction m with
  | nil => funext n; simp [Mono.mul.k, Mono.mul]
  | cons a m ih =>
    funext n
    induction n with
    | nil => simp [Mono.mul.k, Mono.mul]
    | cons b n jh => rw [Mono.mul, ← ih, ← jh]; rfl

def Mono.lt : Mono → Mono → Bool
  | a :: m, b :: n => if a = b then Mono.lt m n else a.1 < b.1 || a.1 == b.1 && a.2 < b.2
  | [], _ :: _ => true
  | _, [] => false

def Poly.add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q =>
    if a.2 = b.2 then (if a.1 + b.1 = 0 then Poly.add p q else (a.1 + b.1, a.2) :: Poly.add p q)
    else if a.2.lt b.2 then a :: Poly.add p (b :: q) else b :: Poly.add (a :: p) q
termination_by p q => p.length + q.length

noncomputable def Poly.add.k (p : Poly) : Poly → Poly :=
  List.rec id (fun a p ih q => List.rec (a :: p) (fun b q jh =>
    if a.2 = b.2 then (if a.1 + b.1 = 0 then ih q else (a.1 + b.1, a.2) :: ih q)
    else if Mono.lt a.2 b.2 then a :: ih (b :: q) else b :: jh) q) p
theorem Poly.add.k_eq : Poly.add.k = Poly.add := by
  funext p
  induction p with
  | nil => funext q; simp [Poly.add.k, Poly.add]
  | cons a p ih =>
    funext q
    induction q with
    | nil => simp [Poly.add.k, Poly.add]
    | cons b q jh => rw [Poly.add, ← ih, ← jh]; rfl

def Poly.sub (p q : Poly) : Poly := p.add (q.map fun x => (-x.1, x.2))

def DT.list : List DT → DT
  | [] => .nil
  | a :: r => .cons a (DT.list r)

/-- The conditions of the calls before a fork or the end, and what is returned. -/
inductive RTree (δ : Type) where
  | ret (needs : List (String × List δ)) (values : List δ)
  | fork (needs : List (String × List δ)) (c : δ) (yes no : RTree δ)
  | more
  deriving Repr, Inhabited

section
variable {m : Type → Type} [Monad m] [Alternative m] (look : Atom → m Nat) (back : Nat → m Atom)

/-- Half of the sum, if its coefficients are even -/
def Poly.half (p : Poly) : Option Poly := if p.all (·.1 % 2 == 0) then some (p.map fun x => (x.1 / 2, x.2)) else none

/-- A number times a monomial: a sum of several terms is an unknown, or twice one. -/
def factor : Poly → m (Int × Mono)
  | [] => pure (0, [])
  | [x] => pure x
  | p => (do pure (1, [(← look (.poly p), 1)])) <|> match p.half with
    | some q => do pure (2, [(← look (.poly q), 1)])
    | none => failure

def Poly.mul (p q : Poly) : m Poly := do
  let a ← factor look p
  let b ← factor look q
  pure (if a.1 * b.1 = 0 then [] else [(a.1 * b.1, a.2.mul b.2)])

def castOf : DT → m Poly
  | .call "set" 0 (.cons (.num n) .nil) => pure (if n = 0 then [] else [(n, [])])
  | .call "set" 0 (.cons (.get i) .nil) => do
    match ← back i with
    | .poly p => pure p
    | _ => failure
  | d => do pure [(1, [(← look (.cast d), 1)])]

def getOf (p : Poly) : m DT := do pure (.get (← look (.poly p)))

def each {α β : Type} (f : α → m β) : List α → m (List β)
  | [] => pure []
  | a :: r => do let b ← f a; let l ← each f r; pure (b :: l)

end

def DT.key : DT → Nat
  | .inp h => h + 1
  | .num n => n % 65521
  | .get i => 3 * i + 2
  | .call _ j a => 5 * a.key + j
  | .nil => 0
  | .cons a r => (a.key + 31 * r.key) % 1048573

def Atom.key : Atom → Nat
  | .poly p => p.foldl (fun h x => x.2.foldl (fun h y => (131 * h + 7 * y.1 + y.2) % 1048573) (h + x.1.natAbs % 251)) 1
  | .cast d => d.key % 1048573

/-- The atoms by number, and their numbers by `Atom.key`. -/
structure Atoms where
  size : Nat := 0
  list : Isa.Sym.Trie Atom := .nil
  index : Isa.Sym.Trie (List Nat) := .nil

def Atoms.back (A : Atoms) (i : Nat) : Option Atom := if i < A.size then A.list.get i else none
def Atoms.look (A : Atoms) (a : Atom) : Option Nat := ((A.index.get a.key).getD []).find? fun i => A.back i = some a

/-- The number of the atom, which is added if it is new. -/
def Atoms.enter (a : Atom) : StateT Atoms Option Nat := fun A =>
  match A.look a with
  | some i => some (i, A)
  | none => some (A.size, ⟨A.size + 1, A.list.set A.size a, A.index.set a.key (A.size :: (A.index.get a.key).getD [])⟩)
def Atoms.recall (i : Nat) : StateT Atoms Option Atom := fun A => (A.back i).map (·, A)

def DT.under (k : Nat) : DT → Bool
  | .get i => i < k
  | .call _ _ a => a.under k
  | .cons a r => a.under k && r.under k
  | _ => true

def Atom.under (k : Nat) : Atom → Bool
  | .poly p => p.all (·.2.all (·.1 < k))
  | .cast d => d.under k

/-- Each atom names atoms before it only. -/
def Atoms.ordered (A : Atoms) : Bool := (List.range A.size).all fun i => (A.back i).all (·.under i)

/-- What an expected tree is written with. -/
structure Sig (α δ : Type) extends Ops α where
  cast : δ → α
  get : α → δ
  call : String → Nat → List δ → δ
  num : Nat → δ
  inp : Nat → δ

def Atoms.sig (A : Atoms) : Sig (Option Poly) (Option DT) where
  zero := some []
  one := some [(1, [])]
  add a b := do pure ((← a).add (← b))
  sub a b := do pure ((← a).sub (← b))
  mul a b := do Poly.mul A.look (← a) (← b)
  cast d := do castOf A.look A.back (← d)
  get a := do getOf A.look (← a)
  call f j l := do pure (.call f j (DT.list (← each id l)))
  num n := some (.num n)
  inp h := some (.inp h)

/-- The conditions are among those known or always met, and the rest agrees. -/
def fits (free : String → Bool) : List (String × List (Option DT)) → RTree (Option DT) → RTree DT → Bool
  | known, .ret n v, .ret n' v' => n'.all (fun x => free x.1 || (n ++ known).contains (x.1, x.2.map some)) && v == v'.map some
  | known, .fork n c a b, .fork n' c' a' b' =>
    n'.all (fun x => free x.1 || (n ++ known).contains (x.1, x.2.map some)) && c == some c' && fits free (n ++ known) a a' && fits free (n ++ known) b b'
  | _, .more, _ => true
  | _, _, _ => false

end NistP.SmallBase.Trace
