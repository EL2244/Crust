import NistP.Arith.Spec
/-! # Groups of words on the sides of arithmetic specifications (checks; proved in Small/Words/Bridge.lean) -/
namespace NistP.Small
open NistP.Arith

/-- Limbs at the places pos, with their lowest bits, their bounds and a bound of the whole; or a mask that stands for 0 or 1. -/
inductive Group where
  | limbs (pos at' most : List Nat) (below : Option Nat) | mask (pos : Nat)
  deriving DecidableEq, Repr, Inhabited

def Group.fe (c : Int) : Group → Fe
  | .limbs pos at' _ _ => (pos.zip at').map fun e => (e.1, c * 2 ^ e.2)
  | .mask pos => [(pos, -1)]

def Group.plain (rs : Ranges) : Group → Bool
  | .limbs pos at' most _ => at'.length ≤ pos.length && pos.length == most.length && pos.all fun i => i < vbase && (rs.get i).lo == 0
  | .mask i => i < vbase && (rs.get i).lo == -1

def Group.bounds (r : Rng) (i : Nat) : Group → Bool
  | .limbs pos _ most _ => (pos.zip most).any fun e => e.1 == i && (e.2 : Int) ≤ r.hi
  | .mask j => j == i && 0 ≤ r.hi

def Group.sum (e : Fe × Rng) : Group → Bool
  | g@(.limbs _ _ _ (some b)) => e.1 == g.fe 1 && e.2.lo ≤ 0 && (b : Int) ≤ e.2.hi + 1
  | _ => false

def linkIn (I : Side) (gs : List Group) : Bool :=
  I.rels.isEmpty && I.dvds.isEmpty && I.elems == gs.map (·.fe 1) && gs.all (·.plain I.words) &&
    I.words.all (fun e => gs.any (·.bounds (I.words.get e.1) e.1)) && I.sums.all fun e => gs.any (·.sum e)

def Group.given (O : Side) (k : Nat) : Group → Bool
  | g@(.limbs pos _ most below) => g.plain O.words && pos.all (· < k) &&
      (pos.zip most).all (fun e => 2 ^ 64 ≤ e.2 + 1 || O.words.any (·.1 == e.1) && (O.words.get e.1).hi ≤ e.2) &&
      below.all fun (b : Nat) => O.sums.any fun e => e.1 == g.fe 1 && e.2.hi < b
  | _ => false

/-- The elements of the side are the groups times c. -/
def linkOut (O : Side) (k : Nat) (c : Int) (gs : List Group) : Bool := O.elems == gs.map (·.fe c) && gs.all (·.given O k)

/-- A number below b in words. -/
def Group.number (pos : List Nat) (b : Nat) : Group :=
  .limbs pos ((List.range pos.length).map (64 * ·)) ((List.range pos.length).map fun k => min (2 ^ 64 - 1) ((b - 1) / 2 ^ (64 * k))) (some b)

/-- The same, of which only the first k words count. -/
def Group.short (pos : List Nat) (b k : Nat) : Group :=
  .limbs pos ((List.range k).map (64 * ·)) ((List.range pos.length).map fun k => min (2 ^ 64 - 1) ((b - 1) / 2 ^ (64 * k))) (some b)

/-- The same as a result: nothing is asked of single words. -/
def Group.result (pos : List Nat) (b : Option Nat) : Group := .limbs pos ((List.range pos.length).map (64 * ·)) (pos.map fun _ => 2 ^ 64 - 1) b

end NistP.Small
