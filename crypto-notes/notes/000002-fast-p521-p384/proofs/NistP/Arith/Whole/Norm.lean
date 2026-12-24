import NistP.Word.Outline
/-!
# Saturation that does not occur

An instruction that saturates chooses between a limit and its result. `desat` takes the result, and asserts at the end of the function
that the sum is far from the limits; a certificate then has to show these assertions.
-/
namespace NistP.Arith.Whole
open Isa Isa.Sym NistP.Word

def least : W := 0x8000000000000000
def quarter : W := 0x4000000000000000

def defOf (d : Trie Stmt) : Atom → Option Stmt
  | .n i => d.get i
  | .c _ => none

def overflows (d : Trie Stmt) (o : Atom) : Option (Atom × Atom) :=
  match defOf d o with
  | some (.op (.ovfAdd 64) u w (.c 0)) => some (u, w)
  | _ => none

def neither (d : Trie Stmt) (e : Atom) : Option Atom :=
  match defOf d e with
  | some (.op .eqz g _ _) => match defOf d g with
    | some (.op .or x _ _) => some x
    | _ => none
  | _ => none

/-- The word `c` is 0 if `u + w` does not overflow and `x` is not 0. -/
def saturates (d : Trie Stmt) (c : Atom) : Option (Atom × Atom × Atom) :=
  match defOf d c with
  | some (.op .xor o e _) =>
    match overflows d o, neither d e with
    | some p, some x => some (p.1, p.2, x)
    | _, _ => match overflows d e, neither d o with
      | some p, some x => some (p.1, p.2, x)
      | _, _ => none
  | _ => (overflows d c).map fun p => (p.1, p.2, .c 1)

def plain (d : Trie Stmt) : Stmt → Stmt
  | .op .mux c s y => if (saturates d c).isSome then .op .add y (.c 0) (.c 0) else .op .mux c s y
  | s => s

/-- `u` is below 2^62 in size; defines the nodes `n` and `n + 1`. -/
def small (n : Nat) (u : Atom) : List Stmt := [.op .add u (.c quarter) (.c 0), .op .ltu (.n n) (.c least) (.c 0), .assert (.n (n + 1))]

def conds (d : Trie Stmt) : List Stmt → Nat → List Stmt
  | [], _ => []
  | .op .mux c _ _ :: r, n =>
    match saturates d c with
    | some (u, w, x) => small n u ++ (small (n + 2) w ++ .assert x :: conds d r (n + 4))
    | none => conds d r n
  | _ :: r, n => conds d r n

def width : List Stmt → Nat
  | [] => 0
  | s :: r => s.width + width r

def desat (f : Fn) : Fn :=
  let d := stmtTrie f.body f.nIn .nil
  ⟨f.nIn, f.body.map (plain d) ++ conds d f.body (f.nIn + width f.body), f.outs⟩

/-- The function on which certificates are checked. -/
def norm (f : Fn) : Fn := desat f

def closed (f : Fn) : Bool := wfBody f.nIn f.body && f.outs.all (·.lt (f.nIn + width f.body))

end NistP.Arith.Whole
