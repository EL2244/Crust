import NistP.Word.Norm
/-!
# One word function in place of another

`covers t d f g`: `g` has the results of `f` and assumes nothing that `f` doesn't assume; the calls in `f` of functions of `t`
are inlined, to the depth `d`.  Code whose instructions were reordered computes such a `g`.  Proofs: `CoversSound.lean`.
-/
namespace NistP.Word
open Isa Isa.Sym

/-- An assumption: a word that is not 0, or the arguments of a function. -/
abbrev Need (α : Type) := Option Nat × List α

abbrev CallN := Nat → List SV → Nat → Bld → List (Need SV) → List SV × Bld × List (Need SV)

def keepN : CallN := fun f args k b n => let r := keepCall f args k b; (r.1, r.2, (some f, args) :: n)

def needStmt (call : CallN) (s : Stmt) (i : Nat) (e : SEnv) (b : Bld) (n : List (Need SV)) : SEnv × Bld × List (Need SV) :=
  match s with
  | .app f args k => let c := call f (args.map e.atom) k b n; (e.setAll i k c.1, c.2)
  | .assert a => (e, b, (none, [e.atom a]) :: n)
  | s => let t := symStmt false keepCall s i e b; (t.1, t.2, n)

def needBody (call : CallN) : List Stmt → Nat → SEnv → Bld → List (Need SV) → SEnv × Bld × List (Need SV)
  | [], _, e, b, n => (e, b, n)
  | s :: r, i, e, b, n => let t := needStmt call s i e b n; needBody call r (i + s.width) t.1 t.2.1 t.2.2

def needFn (call : CallN) (g : Fn) (args : List SV) (b : Bld) (n : List (Need SV)) : List SV × Bld × List (Need SV) :=
  bif wfBody g.nIn g.body then
    let t := needBody call g.body g.nIn (SEnv.setAll .nil 0 g.nIn args) b n
    (g.outs.map t.1.atom, t.2)
  else ([], b, n)

def callN (t : Trie Fn) : Nat → CallN
  | 0 => keepN
  | d + 1 => fun f args k b n =>
    match t.get f with
    | some g => needFn (callN t d) g args b n
    | none => keepN f args k b n

/-- The assumptions by nodes; with `lax`, those that have none are left out. -/
def needAtoms (lax : Bool) : List (Need SV) → Bld → List (Need Atom) → Option (List (Need Atom) × Bld)
  | [], b, acc => some (acc, b)
  | x :: r, b, acc =>
    match toAtoms x.2 b with
    | some (l, b) => needAtoms lax r b ((x.1, l) :: acc)
    | none => bif lax then needAtoms lax r b acc else none

def atomKey : Atom → Nat
  | .c v => v.toNat
  | .n i => i

def needKey (x : Need Atom) : Nat := x.2.foldl (fun h a => (h * 31 + atomKey a) % 1000003) (x.1.getD 0)

def needIn (t : Trie (List (Need Atom))) (x : Need Atom) : Bool := ((t.get (needKey x)).getD []).contains x

def needIndex : List (Need Atom) → Trie (List (Need Atom)) → Trie (List (Need Atom))
  | [], t => t
  | x :: r, t => needIndex r (bif needIn t x then t else t.set (needKey x) (x :: (t.get (needKey x)).getD []))

def needMet (t : Trie (List (Need Atom))) : Need Atom → Bool
  | (none, [.c v]) => !Nat.beq v.toNat 0
  | x => needIn t x

def coversBy (t : Trie Fn) (d : Nat) (f g : Fn) : Bool :=
  let args := (idArgs f.nIn).map ofSlices
  let r := needFn (callN t d) f args (Bld.init f.nIn) []
  let s := needFn keepN g args r.2.1 []
  match toAtoms r.1 s.2.1 with
  | none => false
  | some (x, b) =>
    match toAtoms s.1 b with
    | none => false
    | some (y, b) =>
      match needAtoms true r.2.2 b [] with
      | none => false
      | some (old, b) =>
        match needAtoms false s.2.2 b [] with
        | none => false
        | some (new, b) =>
          finish b && (idArgs f.nIn).all (·.lt f.nIn) && Nat.beq x.length f.outs.length && Nat.beq y.length g.outs.length && x == y &&
            new.all (needMet (needIndex old .nil))

def covers (t : Trie Fn) (d : Nat) (f g : Fn) : Bool :=
  decide (f = g) || Nat.beq f.nIn g.nIn && wfBody g.nIn g.body && coversBy t d f g

end NistP.Word
