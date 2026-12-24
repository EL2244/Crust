import Isa.IR
/-! # INVERT in parts: functions that tie the parts together, and what certificates show of the parts (proved in Small/Words/Inverse.lean) -/
namespace NistP.Small.Inv
open Isa

def nodes (s k : Nat) : List Atom := (List.range k).map fun i => .n (s + i)
def o (p : Op) (a b : Atom) : Stmt := .op p a b (.c 0)
def k (v : Int) : Atom := .c (BitVec.ofInt 64 v)
/-- v in n limbs of 60 bits, the last one signed. -/
def limbsOf (n : Nat) (v : Int) : List W := (List.range n).map fun i => BitVec.ofInt 64 (if i + 1 < n then v / 2 ^ (60 * i) % 2 ^ 60 else v / 2 ^ (60 * i))
def dot (i a b c d : Nat) : List Stmt := [o .mul (.n a) (.n b), o .mul (.n c) (.n d), o .add (.n i) (.n (i + 1))]

/-- f applied t times, from the w nodes at s on; the next node is s + w. -/
def chain (f w : Nat) : Nat → Nat → List Stmt
  | 0, _ => []
  | t + 1, s => .app f (nodes s w) w :: chain f w t (s + w)
def repeatFn (f w t : Nat) : Fn := ⟨w, chain f w t 0, nodes (t * w) w⟩

/-- The state is f, g, d, e in n limbs each, then the counter.  group (an inner batch of divsteps): f, g, counter to u, v, q, r, counter.
exact and mod: u, v, q, r and two numbers to two numbers and 2 or 4 more words. -/
def passFn (n group exact mod : Nat) : Fn :=
  let N := 4 * n + 1
  ⟨N, [.app group [.n 0, .n n, .n (4 * n)] 5] ++ dot (N + 5) N 0 (N + 1) n ++ [o .shr (.n (N + 7)) (k 30)] ++ dot (N + 9) (N + 2) 0 (N + 3) n ++ [o .shr (.n (N + 11)) (k 30),
    .app group [.n (N + 8), .n (N + 12), .n (N + 4)] 5] ++ dot (N + 18) (N + 13) N (N + 14) (N + 2) ++ dot (N + 21) (N + 13) (N + 1) (N + 14) (N + 3) ++
    dot (N + 24) (N + 15) N (N + 16) (N + 2) ++ dot (N + 27) (N + 15) (N + 1) (N + 16) (N + 3) ++
    [.app exact ([.n (N + 20), .n (N + 23), .n (N + 26), .n (N + 29)] ++ nodes 0 (2 * n)) (2 * n + 2),
     .app mod ([.n (N + 20), .n (N + 23), .n (N + 26), .n (N + 29)] ++ nodes (2 * n) (2 * n)) (2 * n + 4)],
   nodes (N + 30) (2 * n) ++ nodes (N + 30 + (2 * n + 2)) (2 * n) ++ [.n (N + 17)]⟩

/-- From nine words to the first state. -/
def startFn (n m scale enter : Nat) : Fn :=
  ⟨9, [.app enter (nodes 0 9) n], (limbsOf n (-m)).map .c ++ nodes 9 n ++ ((limbsOf n 0).map .c ++ (limbsOf n (64 * scale % m)).map .c) ++ [k (-1)]⟩

/-- From the last state to nine words. -/
def tailFn (n m sign mod leave reduce : Nat) : Fn :=
  let N := 4 * n + 1
  ⟨N, [.app sign [.n 0] 1, .app mod ([.n N, k (2 ^ 59), k 0, k 0] ++ nodes (2 * n) n ++ (limbsOf n m).map .c) (2 * n + 4),
    .app leave (nodes (N + 1) n) 9, .app reduce (nodes (N + 1 + (2 * n + 4)) 9) 9], nodes (N + 1 + (2 * n + 4) + 9) 9⟩

def inverseFn (n start passes tail : Nat) : Fn :=
  ⟨9, [.app start (nodes 0 9) (4 * n + 1), .app passes (nodes 9 (4 * n + 1)) (4 * n + 1), .app tail (nodes (9 + (4 * n + 1)) (4 * n + 1)) 9], nodes (9 + (4 * n + 1) + (4 * n + 1)) 9⟩

end NistP.Small.Inv
