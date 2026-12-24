import RowVerifier.RowCheck
import LedgerRules.JoinedDerivation
/-! The record, tied to the objects of a derivation. -/
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows Leaf CompiledCircuits.FrameRows
/-- some object of O, a filling of the bytes b, shows (l, u) at the ports q of one of its rows -/
def At (G : Nat) (b : ByteArray) (cap : Nat) (q : List Nat) (O : List Ob) (l u : W4) : Prop := ∃ y ∈ O, y.1.b = b ∧ y.1.cap = cap ∧ ∃ g < G, let z := ((q.map y.2).drop (8 * g)).take 8; l = decW (dg z 0) ∧ u = decW (dg z 4)
theorem blk8 {α} (f : Nat → List α) (h : ∀ n, (f n).length = 8) : ∀ (l : List Nat) g n, l[g]? = some n → ((l.flatMap f).drop (8 * g)).take 8 = f n
  | a :: l, 0, _, e => by cases e; exact List.take_left' (h _)
  | a :: l, g + 1, n, e => by rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h _)]; exact blk8 f h l g n e
end CompiledCircuits.BlakeRowVerifier
