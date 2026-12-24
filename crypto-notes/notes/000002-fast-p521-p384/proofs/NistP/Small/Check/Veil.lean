import NistP.Word.Norm
/-! # Words that are stored with the bits of v flipped (not trusted: Small/Text/Veil.lean) -/
namespace NistP.Small.Text
open Isa

/-- The nodes that hold flipped words (a choice). -/
def veiled (v : W) (f : Fn) : Nat := (f.body.foldl (init := (f.nIn, 0)) fun (i, b) s =>
  let on : Atom → Bool := fun | .n j => b.testBit j | _ => false
  (i + s.width, if (match s with
    | .op .xor a (.c w) _ | .op .xor (.c w) a _ => w == v && !on a
    | .op .mux _ x y => on x || on y
    | _ => false) then b ||| 1 <<< i else b)).2

def under (v : W) (b : Nat → Bool) (i : Nat) : W := if b i then v else 0
def branch (v : W) (b : Nat → Bool) (i : Nat) : Atom → Option Atom
  | .c w => some (.c (w ^^^ under v b i))
  | .n j => if b j == b i then some (.n j) else none
def bare (b : Nat → Bool) : Atom → Bool | .n j => !b j | _ => true

/-- Statement s at node i, for nodes that hold their words without the mask. -/
def lifted (v : W) (b : Nat → Bool) (i : Nat) (s : Stmt) : Option Stmt :=
  match s with
  | .op .xor (.n a) (.c w) _ | .op .xor (.c w) (.n a) _ => some (.op .xor (.n a) (.c (w ^^^ under v b a ^^^ under v b i)) (.c 0))
  | .op .mux c x y => if bare b c then do pure (.op .mux c (← branch v b i x) (← branch v b i y)) else none
  | s => if s.atoms.all (bare b) && (List.range s.width).all (fun j => !b (i + j)) then some s else none

def liftAll (v : W) (b : Nat → Bool) : Nat → List Stmt → Option (List Stmt)
  | _, [] => some []
  | i, s :: r => do pure ((← lifted v b i s) :: (← liftAll v b (i + s.width) r))

def unveil (v : W) (f : Fn) : Option Fn := do
  let a := veiled v f
  let b (i : Nat) := f.nIn ≤ i && a.testBit i
  let body ← liftAll v b f.nIn f.body
  guard (wfBody f.nIn f.body && wfBody f.nIn body && f.outs.all (bare b) && f.outs.all (·.lt (f.nIn + (body.map (·.width)).sum)))
  pure { f with body }

/-! ## With the choice and the result given -/

def liftsTo (v : W) (b : Nat → Bool) : Nat → List Stmt → List Stmt → Bool
  | _, [], [] => true
  | i, s :: r, s' :: r' => (lifted v b i s).any (·.same s') && liftsTo v b (i + s.width) r r'
  | _, _, _ => false
def unveils (v : W) (t : Nat) (f : Fn) (body : List Stmt) : Bool :=
  let b (i : Nat) := Nat.ble f.nIn i && t.testBit i
  liftsTo v b f.nIn f.body body && wfBody f.nIn f.body && wfBody f.nIn body && f.outs.all (bare b) && f.outs.all (·.lt (f.nIn + (body.map (·.width)).sum))

end NistP.Small.Text
