import NistP.Small.Check.Way
import NistP.Kernel.Flat
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # The values of the nodes that do not depend on the inputs (not trusted: Small/Port/Values.lean) -/
namespace NistP.Small.Values
open Isa Isa.Sym

def at' (t : Trie W) (j : Nat) : W := (t.get j).getD 0
def known (t : Trie W) : List Atom → Bool
  | [] => true
  | .c _ :: r => known t r
  | .n i :: r => bif (t.get i).isSome then known t r else false
def put (t : Trie W) (i : Nat) (v : W) : Trie W := Kernel.Flat.force v.toNat fun n => t.set i (.ofNat 64 n)
def putAll (t : Trie W) (i : Nat) : Nat → List W → Trie W
  | 0, _ => t
  | k + 1, r => putAll (put t i (r.headD 0)) (Nat.succ i) k r.tail
def through (call : Nat → List W → Option (List W)) (t : Trie W) (i : Nat) (s : Stmt) : Trie W :=
  bif known t s.atoms then match s with
    | .op o a b c => put t i (o.eval (a.eval (at' t)) (b.eval (at' t)) (c.eval (at' t)))
    | .cat l => put t i (catEval (at' t) l)
    | .sel x l => put t i ((l.getD (x.eval (at' t)).toNat (.c 0)).eval (at' t))
    | .app f l k => match call f (l.map (·.eval (at' t))) with | some r => putAll t i k r | none => t
    | .assert _ => t
  else t
def body (call : Nat → List W → Option (List W)) : List Stmt → Nat → Trie W → Trie W
  | [], _, t => t
  | s :: r, i, t => body call r (Nat.add i s.width) (through call t i s)
def run (T : Trie Fn) : Nat → Nat → List W → Option (List W)
  | 0, _, _ => none
  | d + 1, f, x => (T.get f).bind fun g => let t := body (run T d) g.body g.nIn (putAll .nil 0 g.nIn x)
    bif known t g.outs then some (g.outs.map (·.eval (at' t))) else none
def advance (T : Trie Fn) : Rev × Trie W → Option (Rev × Trie W)
  | ([], _) => none
  | (e :: r, t) => some (r, through (run T 9) t e.1 e.2)
/-- After n of the statements r, oldest first, the atoms l have the values v. -/
def gives (T : Trie Fn) (r : Rev) (n : Nat) (l : List Atom) (v : List W) : Bool :=
  (Isa.Kernel.iter (advance T) n (r, .nil)).any fun s => known s.2 l && l.map (·.eval (at' s.2)) == v

end NistP.Small.Values
