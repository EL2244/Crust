import NistP.Cores.P521Avx2.Retab
/-! # Parts of a long function as calls (not trusted: the result is compared with the function) -/
namespace NistP.Halves
open Isa Isa.Sym

def renAtom (n k : Nat) (ρ : Trie Nat) : Atom → Atom
  | .n i => .n ((ρ.get i).getD (if i < n then i else i + k))
  | a => a

def renStmt (r : Atom → Atom) : Stmt → Stmt
  | .op o a b c => .op o (r a) (r b) (r c)
  | .cat l => .cat (l.map fun s => { s with src := r s.src })
  | .sel x l => .sel (r x) (l.map r)
  | .app f l k => .app f (l.map r) k
  | .assert a => .assert (r a)

/-- `first`: calls at the beginning (function, arguments, number of results, the nodes that the results replace);
the results of `f` come from function `g` at the nodes `last`. -/
def carve (f : Fn) (first : List (Nat × List Nat × Nat × List Nat)) (g : Nat) (last : List Nat) : Option Fn :=
  let (k, ρ) := first.foldl (fun (k, ρ) e =>
    (k + e.2.2.1, e.2.2.2.zipIdx.foldl (fun ρ x => ρ.set x.1 (f.nIn + k + x.2)) ρ)) (0, Trie.nil)
  let r := renAtom f.nIn k ρ
  Word.flatten .nil 0 ⟨f.nIn, first.map (fun e => .app e.1 (e.2.1.map fun i => r (.n i)) e.2.2.1) ++ f.body.map (renStmt r) ++
    [.app g (last.map fun i => r (.n i)) f.outs.length], nodes (f.nIn + k + width f.body) f.outs.length⟩

def numbers (s : String) : List (List Nat) := (s.splitOn "\n").map fun l => (l.splitOn " ").filterMap (·.toNat?)

end NistP.Halves
