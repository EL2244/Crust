import NistP.GoSmall.Check.Leaf
/-! # Functions that add and subtract words.  Nothing here is trusted: GoSmall/Asm/Linear.lean has the proofs. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Sym

/-- A constant and a sum of multiples of inputs. -/
abbrev Lin := W × List (Nat × W)

def put (i : Nat) (c : W) : List (Nat × W) → List (Nat × W)
  | [] => if c = 0 then [] else [(i, c)]
  | (j, d) :: r => if i = j then (if c + d = 0 then r else (j, c + d) :: r) else if i < j then (if c = 0 then (j, d) :: r else (i, c) :: (j, d) :: r)
      else (j, d) :: put i c r

/-- a + s·b. -/
def Lin.add (a : Lin) (s : W) (b : Lin) : Lin := (a.1 + s * b.1, b.2.foldr (fun e l => put e.1 (s * e.2) l) a.2)

def atomLin (t : Trie Lin) : Atom → Option Lin
  | .c v => some (v, [])
  | .n i => t.get i

def bodyLin : List Stmt → Nat → Trie Lin → Option (Trie Lin)
  | [], _, t => some t
  | .op .add a b _ :: r, i, t => do bodyLin r (i + 1) (t.set i ((← atomLin t a).add 1 (← atomLin t b)))
  | .op .sub a b _ :: r, i, t => do bodyLin r (i + 1) (t.set i ((← atomLin t a).add (-1) (← atomLin t b)))
  | _, _, _ => none

def inputs : Nat → Trie Lin
  | 0 => .nil
  | n + 1 => (inputs n).set n (0, [(n, 1)])

/-- Result j of f is want j, for j < n. -/
def linear (f : Fn) (n : Nat) (want : Nat → Lin) : Bool :=
  wfBody f.nIn f.body && (bodyLin f.body f.nIn (inputs f.nIn)).any fun t =>
    f.outs.length == n && f.outs.zipIdx.all fun e => atomLin t e.1 == some (Lin.add (0, []) 1 (want e.2))

end NistP.GoSmall.Asm
