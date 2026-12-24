import Isa.Sym.Value
import Std.Data.HashMap
/-! # What a state of the executor says of its statements, from what an earlier state says -/
namespace NistP.Kernel
open Isa Isa.Sym

abbrev Made := Nat × List (Nat × Stmt) × Trie (List (Nat × Stmt)) × Trie Stmt

/-- The statements are added again, each with its key and the tables that it enters. -/
def redo : List (Stmt × Nat × Bool × Bool) → Made → Made
  | [], x => x
  | (s, k, m, f) :: l, (next, rev, memo, flags) => redo l (Nat.add next s.width, (next, s) :: rev,
      kif m then memo.set k ((next, s) :: (memo.get k).getD []) else memo, kif f then flags.set next s else flags)

theorem redo_inv {base} : ∀ {l x y}, Inv base x.1 x.2.1 x.2.2.1 x.2.2.2 → redo l x = y → Inv base y.1 y.2.1 y.2.2.1 y.2.2.2
  | [], _, _, h, e => e ▸ h
  | (s, k, m, f) :: l, _, _, h, e => redo_inv (l := l) (h.add s k m f) e

def entries : Trie (List (Nat × Stmt)) → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | .nil, _, _, a => a
  | .node v l r, low, step, a => entries l low (2 * step) (entries r (low + step) (2 * step) ((v.getD []).map (·.1, low + step - 1) ++ a))
/-- From a to b (a search) -/
def added (a b : Bld) : List (Stmt × Nat × Bool × Bool) :=
  let keys := Std.HashMap.ofList (entries b.memo 0 1 [])
  (b.rev.take (b.rev.length - a.rev.length)).reverse.map fun (i, s) => (s, keys.getD i 0, keys.contains i, (b.flags.get i).isSome)

end NistP.Kernel
