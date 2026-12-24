import Proof.Top.Words
/-! # A Keccak routine with all its constant arguments -/
namespace PQ.Top
open PQ.Keccak

inductive Family where
  | runs (q : Pool) (stack n : Nat) (lost : List Nat)
  | skips (q : Pool) (stack n flags : Nat) (skipped : List Nat)
  | chains (q : Pool) (stack n : Nat) (lost : List Nat)
  | absorbs (a64 : Bool) (stack r : Nat)
  | seeds (w a : Nat)

def pairs : List (Nat × Nat) := [1, 2, 3, 4, 5].flatMap fun count => [136, 168].map (count, ·)

/-- The calls, with their stack use in bytes. -/
def Family.calls : Family → List (Common × Nat)
  | .runs q s n lost => pairs.map fun x => (.run q n lost x.1 x.2, s)
  | .skips q s n flags skipped => pairs.map fun x => (.skip q n flags skipped x.1 x.2, s)
  | .chains q s n lost => counts.map fun count => (.chain q n lost count, s)
  | .absorbs a64 s r => counts.map fun count => (.one a64 r count, s)
  | .seeds w a => [(.seed w a, 0)]

def callsOf (l : List (String × Family)) : List (String × Common × Nat) := l.flatMap fun e => e.2.calls.map (e.1, ·)

end PQ.Top
