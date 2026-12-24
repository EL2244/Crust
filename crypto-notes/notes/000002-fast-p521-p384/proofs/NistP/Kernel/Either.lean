import NistP.Word.Lanes
/-! # Functions that agree by cases because both are constant in each case (stands for `sameByCases`) -/
namespace NistP.Word.Lanes
open Isa Isa.Sym

def constTable (G : Prep) (bits : List Bits) (outs : List Nat) : Trie (List W) :=
  let n := 2 ^ bitsLen bits
  let S := Shape.of 0 n
  let l := (allL (evL S G bits (Trie.ofList (List.range n)) depth) (outs.map G.out) .nil).1
  Trie.ofList ((List.range n).map fun c => (constsAt S c l).getD [])

def inTable (T : Trie (List W)) (c : Nat) (ws : List W) : Bool := decide (T.get c = some ws)

def sameConsts (F G : Prep) (bits : List Bits) (outs : List Nat) : Bool :=
  let T := constTable G bits outs
  constLanes F bits outs (inTable T) && constLanes G bits outs (inTable T)

/-- The mask of a sign, as 64 copies of the bit. -/
def signCopies : Stmt → Stmt
  | .op .sar a (.c v) c => bif Nat.beq v.toNat 63 then .cat (List.replicate 64 ⟨a, 63, 1⟩) else .op .sar a (.c v) c
  | s => s

def unsar (f : Fn) : Fn := ⟨f.nIn, f.body.map signCopies, f.outs⟩

def sameByConsts (f g : Fn) (groups : List (List Bits × List Nat)) : Bool :=
  Nat.beq f.outs.length g.outs.length && allBelow (fun j => groups.any (·.2.contains j)) f.outs.length &&
    match prep (unsar f), prep g with
    | some F, some G => groups.all fun p => sameConsts F G p.1 p.2
    | _, _ => false

def sameEither (f g : Fn) (groups : List (List Bits × List Nat)) : Bool := sameByConsts f g groups || sameByCases f g groups

def lanesFirst (f g : Fn) (groups : List (List Bits × List Nat)) : Bool := sameByLanes true f g groups || sameByCases f g groups

end NistP.Word.Lanes
