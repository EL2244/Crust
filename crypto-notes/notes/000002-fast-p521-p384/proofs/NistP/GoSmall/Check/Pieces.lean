import NistP.GoSmall.Check.Blocks
/-! # A function on words, cut into functions on elements.  Nothing here is trusted: GoSmall/Asm/Pieces.lean has the proofs. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Sym NistP.Word

/-- Function number id, on the inputs at ins, gives the results at out. -/
structure Piece where
  id : Nat
  ins : List (List Nat)
  out : List Nat
  deriving Repr, Inhabited

def calls (n : Nat) : List Piece → List Stmt × List Atom
  | [] => ([], [])
  | c :: r => let t := calls (n + c.out.length) r; (.app c.id (c.ins.flatten.map .n) c.out.length :: t.1, (List.range' n c.out.length).map .n ++ t.2)
/-- The pieces, and the inputs at keep. -/
def wrap (n : Nat) (l : List Piece) (keep : List Nat) : Fn := ⟨n, (calls n l).1, (calls n l).2 ++ keep.map .n⟩

def Piece.shift (o : Nat) (c : Piece) : Piece := { c with ins := c.ins.map (·.map (o + ·)) }
/-- The pieces and the results at keep, with inputs counted from o on. -/
def cut (t : Trie Fn) (l : List Piece) (o : Nat) (keep : List Nat) (f : Fn) : Bool :=
  ((l.map (·.shift o)).all (·.ins.flatten.all (· < f.nIn)) && (keep.map (o + ·)).all (· < f.nIn)) &&
    sameFn t 8 (f.pick ((l.map (·.shift o)).flatMap (·.out) ++ keep)) (wrap f.nIn (l.map (·.shift o)) (keep.map (o + ·)))

/-- The places of element i. -/
def group (L i : Nat) : List Nat := List.range' (L * i) L

end NistP.GoSmall.Asm
