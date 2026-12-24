import Proof.Top.Strs
import Isa.Sym.Trie
/-!
# A checker for trees

It follows a tree with a table of atoms: byte strings with a symbolic term that says how they were computed. Each string of the
execution is described by pieces of atoms. The rules for calls and loops are a parameter, given for each scheme.
-/
namespace PQ.Top
open NistP.Edge Isa.Sym

inductive Cond (N : Type) where
  | tt
  | zero (x : Str) | same (x y : Str) | lt (x y : Str) | eq (x y : Str)
  | sat (n : N)
  | not (c : Cond N) | and (c d : Cond N)
  deriving DecidableEq

inductive Node (N : Type) where
  | free
  | bin (o : Op) (t : Ty) (a b : Str)
  | cast (s t : Ty) (a : Str)
  | ext (n : N)
  deriving DecidableEq

/-- An atom; for a word, the condition under which it is zero and whether it is 0 or 1. -/
structure Entry (N : Type) where
  node : Node N
  word : Option (Cond N × Bool)

structure St (N : Type) where
  n : Nat
  tab : Trie (Entry N)
  rev : List (Nat × Node N)
  known : List (Cond N × Bool)

structure Names where
  m : Nat
  strs : Trie Str
  whole : Trie Nat

inductive Arg where
  | part (l : Str)
  | whole (a : Nat)
  | «at» (l ix : Str) (scale n : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Leaf (N : Type) where
  code : Nat
  st : St N
  vals : List Str

/-- A part of a value at a leaf of a subtree: a piece from before the subtree, or an atom with a fact. -/
inductive Part (N : Type) where
  | keep (p : Piece) | fact (n : N) (len : Nat) (word : Option (Cond N × Bool))
  deriving DecidableEq

structure Rules (N L : Type) where
  call : List Nat → List Arg → St N → Option (St N × List Str)
  upTo : St N → Str → Nat → Bool
  /-- What holds at all leaves of a subtree that began in the given state. -/
  join : St N → List (Leaf N) → Option (St N × List Str)
  enter : St N → List Str → Option (St N × List Str × L)
  again : L → St N → List Str → Bool

/-- For joins by parts. -/
structure Facts (N : Type) where
  below : N → Nat → Bool
  holds : St N → N → Str → Bool
  decide : St N → N → Option Bool

variable {N L : Type} [DecidableEq N]

def St.push (S : St N) (e : Entry N) : St N := ⟨S.n + 1, S.tab.set S.n e, (S.n, e.node) :: S.rev, S.known⟩

def findNode (x : Node N) : List (Nat × Node N) → Option Nat
  | [] => none
  | e :: r => if e.2 = x then some e.1 else findNode x r

/-- Only atoms with an index of at least `lo` are searched. -/
def findAfter (lo : Nat) (x : Node N) : List (Nat × Node N) → Option Nat
  | [] => none
  | e :: r => bif Nat.blt e.1 lo then none else if e.2 = x then some e.1 else findAfter lo x r

def Str.top : Str → Nat
  | [] => 0
  | .seg s :: r => let m := Str.top r; bif Nat.ble s.a m then m else s.a
  | _ :: r => Str.top r

def St.internAfter (S : St N) (lo : Nat) (e : Entry N) : Nat × St N :=
  match (findAfter lo e.node S.rev).filter fun a => (S.tab.get a).any fun d => d.node = e.node with
  | some a => (a, S)
  | none => (S.n, S.push e)

/-- The atom with this term: an existing one, or a new one. -/
def St.intern (S : St N) (e : Entry N) : Nat × St N :=
  S.internAfter (match e.node with | .bin _ _ a b => (a ++ b).top | .cast _ _ a => a.top | _ => 0) e

def St.ext (S : St N) (a : Nat) : Option N :=
  match S.tab.get a with
  | some ⟨.ext n, _⟩ => some n
  | _ => none

def atom (a n : Nat) : Str := [.seg ⟨a, 0, n⟩]

/-! ## Conditions -/

def Cond.both : Cond N → Cond N → Cond N
  | .tt, d => d
  | .and a b, d => .and a (b.both d)
  | c, d => if d = .tt then c else .and c d

def Cond.neg : Cond N → Cond N
  | .not c => c
  | c => .not c

def assume : Cond N → Bool → List (Cond N × Bool) → List (Cond N × Bool)
  | .not c, v, k => assume c (!v) k
  | .and c d, true, k => assume c true (assume d true k)
  | c, v, k => (c, v) :: k

def look (c : Cond N) : List (Cond N × Bool) → Option Bool
  | [] => none
  | e :: r => if e.1 = c then some e.2 else look c r

def Cond.value (k : List (Cond N × Bool)) : Cond N → Option Bool
  | .tt => some true
  | .not c => (c.value k).map (!·)
  | .and c d =>
    match look (.and c d) k, c.value k, d.value k with
    | some v, _, _ => some v
    | _, some false, _ | _, _, some false => some false
    | _, some true, some true => some true
    | _, _, _ => none
  | c => look c k

def St.zero (S : St N) : Str → Cond N × Bool
  | [.const v n] => (if v % 256 ^ n = 0 then .tt else .not .tt, Nat.ble (v % 256 ^ n) 1)
  | [.seg ⟨a, 0, 8⟩] => ((S.tab.get a).bind (·.word)).getD (.zero (atom a 8), false)
  | x => (.zero x, false)

/-- The number, if the known conditions determine it. -/
def St.value (S : St N) (x : Str) : Option Nat :=
  match (S.zero x).1.value S.known with
  | some true => some 0
  | some false => if (S.zero x).2 then some 1 else none
  | none => none

def binWord (S : St N) (o : Op) (t : Ty) (a b : Str) : Option (Cond N × Bool) :=
  let x := S.zero a
  let y := S.zero b
  match o with
  | .or => some (x.1.both y.1, x.2 && y.2)
  | .and => if x.2 && y.2 then some ((x.1.neg.both y.1.neg).neg, true) else none
  | .eq => some (if y.1 = .tt then x.1.neg else .not (.eq a b), true)
  | .ne => some (if y.1 = .tt then x.1 else .eq a b, true)
  | .lt => if t.signed then none else some (.not (.lt a b), true)
  | _ => none

def castWord (S : St N) (s t : Ty) (a : Str) : Option (Cond N × Bool) :=
  if (S.zero a).2 && Nat.ble 2 s.bits && Nat.ble 1 t.bits then some (S.zero a) else none

/-! ## From the strings of the execution to atoms -/

def Names.push (E : Names) : List Str → Names
  | [] => E
  | l :: r => Names.push ⟨E.m + 1, E.strs.set E.m l, E.whole⟩ r

def Names.raw (E : Names) : Str → Option Str
  | [] => some []
  | .const v n :: r => (E.raw r).map (.const v n :: ·)
  | .seg s :: r => (E.strs.get s.a).bind fun l => if s.lo + s.n ≤ l.len then (E.raw r).map (l.part s.lo s.n ++ ·) else none
  | p :: r => (E.raw r).map (.junk p.len :: ·)

def Names.str (E : Names) (l : Str) : Option Str := (E.raw l).map Str.norm
def Names.solid (E : Names) (l : Str) : Option Str := (E.str l).filter Str.solid

def Names.arg (E : Names) : In → Option Arg
  | .part l none n => if n ≤ l.len then (E.str (l.take n)).map .part else none
  | .part l (some ix) n => (E.str l).bind fun l => (E.solid [.seg ix.s]).map (.at l · ix.scale n)
  | .whole a => (E.whole.get a).map .whole

def all {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: r => (f a).bind fun b => (all f r).map (b :: ·)

/-! ## Joining the leaves of a subtree -/

def Part.len : Part N → Nat
  | .keep p => p.len
  | .fact _ k _ => k

def Cond.under (b : N → Nat → Bool) : Cond N → Nat → Bool
  | .tt, _ => true
  | .zero x, k => x.below k
  | .same x y, k | .lt x y, k | .eq x y, k => x.below k && y.below k
  | .sat n, k => b n k
  | .not c, k => c.under b k
  | .and c d, k => c.under b k && d.under b k

def Facts.value (R : Facts N) (S : St N) : Cond N → Option Bool
  | .sat n => R.decide S n
  | .not (.sat n) => (R.decide S n).map (!·)
  | c => c.value S.known

def wordOk (R : Facts N) (k : Nat) (S : St N) (x : Str) : Option (Cond N × Bool) → Bool
  | none => true
  | some z => x.solid && Nat.beq x.len 8 && z.1.under R.below k && (!z.2 || (S.zero x).2 || S.value x == some 0) &&
      ((S.zero x).1 = z.1 || ((S.zero x).1.value S.known).any fun v => R.value S z.1 == some v)

/-- The value `x` at a leaf consists of these parts. -/
def fits (R : Facts N) (k : Nat) (S : St N) : List (Part N) → Str → Bool
  | [], x => Nat.beq x.len 0
  | p :: r, x => Nat.ble p.len x.len && fits R k S r (x.drop p.len) &&
    match p with
    | .keep (.junk _) => true
    | .keep p => Str.below k [p] && (x.take p.len).norm == Str.norm [p]
    | .fact n len w => R.below n k && R.holds S n (x.take len).norm && wordOk R k S (x.take len).norm w

def allFit (R : Facts N) (k : Nat) (S : St N) : List (List (Part N)) → List Str → Bool
  | [], [] => true
  | a :: r, x :: t => fits R k S a x && allFit R k S r t
  | _, _ => false

/-! A default guess: `canon` gives a fact on a piece that does not depend on the path that led to it. -/

def partOf (canon : St N → Piece → Option N) (k : Nat) (S : St N) (p : Piece) : Part N :=
  match canon S p with
  | some n => .fact n p.len none
  | none => .keep (if Str.below k [p] then p else .junk p.len)

def partsLen : List (Part N) → Nat
  | [] => 0
  | p :: r => p.len + partsLen r

def meet : List (Part N) → List (Part N) → List (Part N)
  | p :: r, q :: t =>
    if p = q then p :: meet r t else if p.len = q.len then .keep (.junk p.len) :: meet r t else [.keep (.junk (partsLen (p :: r)))]
  | l, _ => l

def meets : List (List (Part N)) → List (List (Part N)) → Option (List (List (Part N)))
  | [], [] => some []
  | a :: r, b :: t => if partsLen a = partsLen b ∧ a.length = b.length then (meets r t).map (meet a b :: ·) else
      if partsLen a = partsLen b then (meets r t).map ([.keep (.junk (partsLen a))] :: ·) else none
  | _, _ => none

def shared (R : St N → Piece → Option N) (k : Nat) : List (Leaf N) → Option (List (List (Part N)))
  | [] => none
  | [l] => some (l.vals.map (·.map (partOf R k l.st)))
  | l :: r => (shared R k r).bind (meets (l.vals.map (·.map (partOf R k l.st))))

def placeIn : List (Part N) → St N → Str × St N
  | [], S => ([], S)
  | .keep p :: r, S => let x := placeIn r S; (p :: x.1, x.2)
  | .fact n k w :: r, S => let x := placeIn r (S.push ⟨.ext n, w⟩); (.seg ⟨S.n, 0, k⟩ :: x.1, x.2)

def places : List (List (Part N)) → St N → List Str × St N
  | [], S => ([], S)
  | a :: r, S => let x := placeIn a S; let y := places r x.2; (x.1.norm :: y.1, y.2)

def joinBy (R : Facts N) (guess : St N → List (Leaf N) → Option (List (List (Part N)))) (S : St N) :
    List (Leaf N) → Option (St N × List Str)
  | [l] => some (l.st, l.vals)
  | ls => ((guess S ls).filter fun c => ls.all fun l => allFit R S.n l.st c l.vals).map fun c => let x := places c S; (x.2, x.1)

end PQ.Top
