import NistP.GoSmall.Check.TraceActs
import NistP.GoSmall.Check.Model
import NistP.GoSmall.Check.Tab
/-!
# Calls on unknowns

Not trusted: `Trace/Sound.lean`.  An element is a sum of monomials in atoms; a sum that is multiplied becomes an atom, up to a factor.
An atom is named by a prime and a monomial is the product of the names.  Coefficients are residues modulo p.  So the order and grouping of
products, constant factors and the places of values do not matter.  The tables of atoms and values are found beforehand and only read.
-/
namespace NistP.GoSmall.Trace

abbrev Poly := List (Nat × Nat)      -- coefficient and monomial

/-- Data; `out i j` is result j of the call that is atom number i. -/
inductive DT where
  | inp (h : Nat) | num (n : Nat) | get (p : Poly) | out (i j : Nat) | nil | bad
  deriving Inhabited, BEq, Hashable

inductive Atom where
  | poly (p : Poly) | cast (d : DT) | call (f : String) (l : List DT)
  deriving Inhabited, BEq, Hashable

structure Entry where
  name : Nat
  atom : Atom
  factors : List Nat      -- these are below the name, and the monomials divide a power of their product
  deriving Inhabited

/-- The bytes as a number.  The kernel keeps the result for each text. -/
def codeOf (b : ByteArray) : Nat := b.data.toList.foldl (fun n x => 256 * n + x.toNat) 1
def codeC (s : String) : Nat := codeOf s.toByteArray
noncomputable def code (s : String) : Nat := String.rec (fun b _ => codeOf b) s
@[csimp] theorem code_eq : @code = @codeC := rfl

def Poly.addTo (n c m : Nat) (p : Poly) (rest : Poly → Poly) : Poly → Poly
  | [] => (c, m) :: p
  | (d, k) :: q =>
    bif Nat.beq m k then (bif Nat.beq ((c + d) % n) 0 then rest q else ((c + d) % n, m) :: rest q)
    else bif Nat.ble m k then (c, m) :: rest ((d, k) :: q) else (d, k) :: Poly.addTo n c m p rest q
def Poly.add (n : Nat) : Poly → Poly → Poly
  | [] => fun q => q
  | (c, m) :: p => Poly.addTo n c m p (Poly.add n p)
def Poly.neg (n : Nat) : Poly → Poly
  | [] => []
  | (c, m) :: p => (n - c % n, m) :: Poly.neg n p
def Poly.sub (n : Nat) (p q : Poly) : Poly := p.add n (q.neg n)
/-- The second is `g` times the first. -/
def Poly.times (n g : Nat) : Poly → Poly → Bool
  | [], [] => true
  | (c, m) :: p, (d, k) :: q => Nat.beq m k && (Nat.beq (g * c % n) d && Poly.times n g p q)
  | _, _ => false
def Poly.same : Poly → Poly → Bool
  | [], [] => true
  | (c, m) :: p, (d, k) :: q => Nat.beq m k && (Nat.beq c d && Poly.same p q)
  | _, _ => false
def DT.same : DT → DT → Bool
  | .inp a, .inp b | .num a, .num b => Nat.beq a b
  | .get a, .get b => a.same b
  | .out i j, .out k l => Nat.beq i k && Nat.beq j l
  | .nil, .nil => true
  | _, _ => false
def sames : List DT → List DT → Bool
  | [], [] => true
  | a :: l, b :: r => a.same b && sames l r
  | _, _ => false

def Poly.key : Poly → Nat → Nat
  | [], h => h
  | (_, m) :: p, h => Poly.key p (h * 1000003 + m)
def DT.key : DT → Nat
  | .inp a => a | .num a => a + 7 | .get p => p.key (p.headD (3, 3)).1 | .out i j => 509 * i + j | _ => 11
def keys : List DT → Nat → Nat
  | [], h => h
  | a :: l, h => keys l (h * 1000003 + a.key)
def Atom.key : Atom → Nat
  | .poly p => p.key 1 | .cast d => d.key | .call f l => keys l (code f)
/-- The second is the first, or for sums a multiple by its first coefficient. -/
def Atom.fits (n : Nat) : Atom → Atom → Bool
  | .poly p, .poly q => p.times n (q.headD default).1 q
  | .cast d, .cast e => d.same e
  | .call f l, .call g r => Nat.beq (code f) (code g) && sames l r
  | _, _ => false

abbrev Entries := Tab Entry 5
abbrev Values := Tab Poly 5
tab_access atomIn withAtomIn : Entry, 5
tab_access atomsAt withAtoms : Entries, 14
tab_access valueIn withValueIn : Poly, 5
tab_access valuesAt withValues : Values, 15
tab_access slotsAt withSlots : Nat, 9
tab_access datumAt withDatum : DT, 16

structure Book where
  atoms : Tab Entries 14
  count : Nat
  slots : Tab Nat 9      -- for each key eight numbers of atoms, plus 1, in 20 bits each
  values : Tab Values 15

/-- What the run asks of the tables: the number and the name of an atom, and value number v. -/
structure Oracle where
  look : Atom → Option (Nat × Nat)
  value : Nat → Poly
  put : Nat → Poly → Bool

/-- Blocks of 32: the kernel keeps those that it has found. -/
def Book.atom (T : Book) (i : Nat) : Entry := forced (Nat.shiftRight i 5) fun j => atomIn (atomsAt T.atoms j) i

def Book.among (T : Book) (n : Nat) (a : Atom) : List Unit → Nat → Option (Nat × Nat)
  | [], _ => none
  | _ :: r, s =>
    forced (Nat.pred (Nat.land s 1048575)) fun i =>
    match T.atom i with
    | ⟨name, b, _⟩ => bif Nat.blt i T.count && b.fits n a then some (i, name) else bif Nat.beq (Nat.shiftRight s 20) 0 then none else T.among n a r (Nat.shiftRight s 20)
def slot (a : Atom) : Nat := a.key % 1048573
def Book.look (T : Book) (n : Nat) (a : Atom) : Option (Nat × Nat) :=
  let k := slot a
  T.among n a [(), (), (), (), (), (), (), ()] (Nat.mod (Nat.shiftRight (slotsAt T.slots (Nat.shiftRight k 11)) (160 * Nat.land k 2047)) (2 ^ 160))
def Book.value (T : Book) (v : Nat) : Poly := forced v fun v => match forced (Nat.shiftRight v 5) fun j => valueIn (valuesAt T.values j) v with | [] => [] | a :: r => a :: r
def Book.oracle (T : Book) (n : Nat) : Oracle := ⟨T.look n, T.value, fun v p => (T.value v).same p⟩

/-- The conditions of the calls before a fork or the end, and what is returned. -/
inductive RTree (δ : Type) where
  | ret (needs : List (String × List δ)) (values : List δ)
  | fork (needs : List (String × List δ)) (c : δ) (yes no : RTree δ)
  | more
  deriving Repr, Inhabited

/-- The same with the conditions as a set of numbers of atoms. -/
inductive XTree where
  | ret (needs : Nat) (values : List DT)
  | fork (needs : Nat) (c : DT) (yes no : XTree)
  | more
  deriving Inhabited

section
variable (O : Oracle) (n : Nat)

def factor : Poly → Option (Nat × Nat)
  | [] => some (0, 1)
  | (c, m) :: p => bif p.isEmpty && Nat.ble m (2 ^ 128) then some (c, m) else (O.look (.poly ((c, m) :: p))).map fun x => (c, x.2)

def Poly.mul (p q : Poly) : Option Poly :=
  bif q.same [(1, 1)] then some p else
  match factor O p with
  | none => none
  | some (a, m) => match factor O q with
    | none => none
    | some (b, k) => bif Nat.beq (a * b % n) 0 then some [] else some [(a * b % n, m * k)]

def castOf : DT → Option Poly
  | .num k => some (bif Nat.beq (k % n) 0 then [] else [(k % n, 1)])
  | .get p => some p
  | .bad => none
  | d => (O.look (.cast d)).map fun x => [(1, x.2)]

/-- A number that is set is itself. -/
def plain (f : String) : List DT → Option DT
  | [.num k] => bif Nat.beq (code f) (code "set") then some (.num k) else none
  | [.get p] => bif Nat.beq (code f) (code "set") then some (.get p) else none
  | _ => none

def callOf (f : String) (j : Nat) (l : List DT) : DT :=
  match plain f l with
  | some d => bif Nat.beq j 0 then d else .bad
  | none => match O.look (.call f l) with
    | some x => .out x.1 j
    | none => .bad

/-- What an expected tree is written with. -/
structure Sig (α δ : Type) extends Ops α where
  cast : δ → α
  get : α → δ
  call : String → Nat → List δ → δ
  num : Nat → δ
  inp : Nat → δ

def two (f : Poly → Poly → Option Poly) : Option Poly → Option Poly → Option Poly
  | some a, some b => f a b
  | _, _ => none

def Oracle.sig : Sig (Option Poly) DT where
  zero := some []
  one := some [(1, 1)]
  add := two fun a b => some (a.add n b)
  sub := two fun a b => some (a.sub n b)
  mul := two (Poly.mul O n)
  cast := castOf O n
  get a := match a with | some a => .get a | none => .bad
  call := callOf O
  num := .num
  inp := .inp

/-- A residue may always be set. -/
def residue (f : String) : List DT → Bool
  | [.get _] => Nat.beq (code f) (code "set")
  | _ => false

def needed (k : Nat) (x : String × List DT) : Nat :=
  bif residue x.1 x.2 then k else match O.look (.call x.1 x.2) with
    | some y => Nat.lor k (Nat.shiftLeft 1 y.1)
    | none => k

def RTree.sets : RTree DT → XTree
  | .ret l v => .ret (l.foldl (needed O) 0) v
  | .fork l c a b => .fork (l.foldl (needed O) 0) c a.sets b.sets
  | .more => .more
end

end NistP.GoSmall.Trace
