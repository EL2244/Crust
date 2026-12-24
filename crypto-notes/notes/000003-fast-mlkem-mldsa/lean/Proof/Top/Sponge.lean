import Proof.Top.Check
import Proof.Top.Words
/-! # Rules for the Keccak routines: states are atoms, independent of the slot and call that compute them -/
namespace PQ.Top
open Isa.Sym PQ.Keccak

/-- A constant, plus the length of an atom. -/
structure Num where
  ghost : Option Nat
  c : Nat
  deriving DecidableEq, Repr

inductive KN where
  | perm (a b : Str)             -- the permutation of the XOR of two strings of 200 bytes
  | after (k : Nat) (n : Num)    -- n permutations of atom k
  | part (a b : Str) (r : Nat)   -- the first r rounds
  deriving DecidableEq

def Num.below (n : Num) (k : Nat) : Bool := n.ghost.all (Nat.blt · k)

def KN.below : KN → Nat → Bool
  | .perm a b, k | .part a b _, k => a.below k && b.below k
  | .after a n, k => Nat.blt a k && n.below k

variable {X : Type} [DecidableEq X]

def nothing : Str := [.const 0 200]

def KN.top : KN → Nat
  | .perm a b | .part a b _ => (a ++ b).top
  | .after k _ => k

def St.state (S : St (KN ⊕ X)) (n : KN) : Str × St (KN ⊕ X) := let x := S.internAfter n.top ⟨.ext (.inl n), none⟩; (atom x.1 200, x.2)

def squeezeOn (S : St (KN ⊕ X)) (a : Str) : KN :=
  match a with
  | [.seg ⟨k, 0, 200⟩] =>
    match S.ext k with
    | some (.inl (.after k' n)) => .after k' ⟨n.ghost, n.c + 1⟩
    | some (.inl (.perm ..)) => .after k ⟨none, 1⟩
    | _ => .perm a nothing
  | _ => .perm a nothing

/-- XORs a block into a state and permutes. -/
def St.absorb (S : St (KN ⊕ X)) (a b : Str) : Str × St (KN ⊕ X) :=
  let b := (b ++ [Piece.const 0 (200 - b.len)]).norm
  if a.solid && b.solid then S.state (if b = nothing then squeezeOn S a else if a = nothing then .perm b nothing else .perm a b)
  else ([.junk 200], S)

/-- The states after each of the blocks. -/
def St.chain (S : St (KN ⊕ X)) (a : Str) : List Str → List Str × St (KN ⊕ X)
  | [] => ([], S)
  | b :: r => let x := S.absorb a b; let y := x.2.chain x.1 r; (x.1 :: y.1, y.2)

def chop : Nat → Str → List Str
  | 0, _ => []
  | n + 1, l => (l.take 8).norm :: chop n (l.drop 8)

def parts : List Arg → Option Str
  | [] => some []
  | .part l :: r => (parts r).map (l ++ ·)
  | _ => none

def wordAt (x : Trie Str) (j : Nat) : Str := (x.get j).getD [.const 0 8]
def glue (l : List Str) : Str := Str.norm l.flatten
def lane (s : Str) (i : Nat) : Str := bif Nat.blt i 25 then s.part (8 * i) 8 else [.const 0 8]

def blocksOf (q : Pool) (r count : Nat) (x : Trie Str) (j : Nat) : List Str :=
  (List.range count).map fun b => if j < 2 then glue ((List.range r).map fun i => wordAt x (q.size + r * (count * j + b) + i)) else []

/-- For each slot, the states at the start and after each block. -/
def St.slots (q : Pool) (r count : Nat) (x : Trie Str) : List Nat → St (KN ⊕ X) → List (List Str) × St (KN ⊕ X)
  | [], S => ([], S)
  | j :: t, S =>
    let a := glue ((List.range 25).map fun i => wordAt x (q.place i j))
    let y := S.chain a (blocksOf q r count x j)
    let z := St.slots q r count x t y.2
    ((a :: y.1) :: z.1, z.2)

def stateAt (l : List (List Str)) (j b : Nat) : Str := (l.getD j []).getD b []

def finalWords (q : Pool) (n count : Nat) (x : Trie Str) (l : List (List Str)) (places : List Nat) : List Str :=
  places.map fun p => match q.find n p with
    | some (j, i) => lane (stateAt l j count) i
    | none => wordAt x p

def cutS : List Nat → List Str → Option (List Str)
  | [], _ => some []
  | n :: r, y => if n % 8 = 0 ∧ n / 8 ≤ y.length then (cutS r (y.drop (n / 8))).map (glue (y.take (n / 8)) :: ·) else none

def seededWord (w a rate : Nat) (x : Trie Str) (i j : Nat) : Option Str :=
  let v := if i < a then wordAt x (25 * w + 1 + i) else if i = a then wordAt x (25 * w + 1 + a + j) else [.const 0 8]
  if 8 * i + 8 = rate then
    match v with
    | [.const c 8] => some [.const (c % 2 ^ 64 ^^^ 0x8000000000000000) 8]
    | _ => none
  else some v

def runRule (q : Pool) (n : Nat) (lost : List Nat) (count step : Nat) (x : Trie Str) (S : St (KN ⊕ X)) : Option (St (KN ⊕ X) × List Str) :=
  let l := St.slots q 17 count x (List.range n) S
  if 0 < count then (cutS (runSig q 0 n lost count step).outSizes (finalWords q n count x l.1 (q.without lost) ++
    (List.range n).flatMap fun j => (List.range ((step * (count - 1) + 168) / 8)).map fun w =>
      let b := min (8 * w / step) (count - 1)
      lane (stateAt l.1 j (b + 1)) (w - b * (step / 8)))).map (l.2, ·) else none

def zerosAt (q : Pool) (count : Nat) (x : Trie Str) (j : Nat) : Bool :=
  (List.range (17 * count)).all fun i => wordAt x (q.size + 17 * count * j + i) == [.const 0 8]

def wordRule (c : Common) (x : Trie Str) (S : St (KN ⊕ X)) : Option (St (KN ⊕ X) × List Str) :=
  match c with
  | .run q n lost count step => runRule q n lost count step x S
  | .skip q n _ skipped count step => if skipped.all (zerosAt q count x) then runRule q n [] count step x S else none
  | .chain q n lost count =>
    let l := St.slots q 17 count x (List.range n) S
    (cutS (chainSig q 0 n lost count).outSizes (finalWords q n count x l.1 (q.without lost) ++
      (List.range n).flatMap fun j => (List.range 8).map fun w => lane (stateAt l.1 j count) w)).map (l.2, ·)
  | .one a64 r count =>
    let l := St.slots (lone a64) r count x (List.range 1) S
    (cutS [200] (finalWords (lone a64) 1 count x l.1 (List.range 25))).map (l.2, ·)
  | .seed w a =>
    match wordAt x (25 * w) with
    | [.const v 8] =>
      let m := v % 256
      ([0, 72, 136, 168].find? fun rate => (maskWord rate m).toNat = v % 2 ^ 64).bind fun rate =>
        if m < 2 ^ w then
          (all (fun p => if m.testBit (p % w) then seededWord w a rate x (p / w) (p % w) else some (wordAt x p)) (List.range (25 * w))).bind
            fun y => (cutS [200 * w] y).map (S, ·)
        else none
    | _ => none
  | _ => none

def commonRule (c : Common) (args : List Arg) (S : St (KN ⊕ X)) : Option (St (KN ⊕ X) × List Str) :=
  match c, args with
  | .wipe _ n, _ => some (S, [Str.norm [.const 0 n]])
  | .spoil _, _ => some (S, [])
  | .memcmp _, [.part a, .part b] =>
    if a.solid && b.solid then some (S.push ⟨.free, some (.same a b, false)⟩, [atom S.n 8]) else none
  | c, args => (parts args).bind fun l => wordRule c (Trie.ofList (chop (l.len / 8) l)) S

/-- The state after rounds r to r' - 1. -/
def St.ride (S : St (KN ⊕ X)) (r r' : Nat) (s b : Str) : Str × St (KN ⊕ X) :=
  let go (a b : Str) := if r' = 24 then S.absorb a b else S.state (.part a b r')
  if r = 0 then (if s.solid && b.solid && Nat.beq s.len 200 then go s b else ([.junk 200], S)) else
  match s with
  | [.seg ⟨k, 0, 200⟩] =>
    match S.ext k with
    | some (.inl (.part a b t)) => if t = r ∧ r ≤ r' ∧ r ≠ 24 ∧ a.solid ∧ b.solid ∧ a.len = 200 then go a b else ([.junk 200], S)
    | _ => ([.junk 200], S)
  | _ => ([.junk 200], S)

def ridingRule (rule : List Arg → St (KN ⊕ X) → Option (St (KN ⊕ X) × List Str)) (n r r' : Nat) (args : List Arg) (S : St (KN ⊕ X)) :
    Option (St (KN ⊕ X) × List Str) :=
  (rule (args.take n) S).bind fun x =>
    match args.drop n with
    | [.part s, .part b] => if r = 0 then let y := x.1.ride r r' s b; some (y.2, x.2 ++ [y.1]) else none
    | [.part s] => if r = 0 then none else let y := x.1.ride r r' s []; some (y.2, x.2 ++ [y.1])
    | _ => none

end PQ.Top
