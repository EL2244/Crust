import Aggregate.Honest.Statement.RegistrationTest

/-!
# The root of a tree over pairs of ring elements, on machine words

The ring form, the tree and the form for unregistered keys hash the same kind of tree as the module form, with 128 columns
for the pairs. This file imports no library, so that the program can be compiled.
-/

namespace Aggregate.Honest.Reg.Pair

/-- Log2 of the slots, the count of power columns, the words of the two halves of a leaf, the domain of leaves, and the
words before the cap. -/
structure Shape where
  (ln np m0 m1 dom : Nat)
  pre : List UInt64

variable (S : Shape) (R : Rows) (n : Nat) (salt : List UInt64)

/-- The exponent of power column j. -/
def exponent (j : Nat) : Nat :=
  if j < 7 then j + 1 else if j < 14 then (j - 6) * 2 ^ 3 else if j < 14 + (2 ^ (S.ln / 2) - 1) then (j - 13) * 2 ^ 6
  else (j - 13 - (2 ^ (S.ln / 2) - 1)) * 2 ^ (6 + S.ln / 2)

/-- The first m words of half h of leaf i. The columns in k serve if they belong to this point. -/
def half (k : Nat × Array (Array Nat)) (h i m : Nat) : List UInt64 :=
  let z := point h i
  let y := power (prime h) 24 1 z 64
  let C := if y = k.1 then k.2 else columns R n h y
  let p := powers (prime h) z 64 1 #[]
  let dot (j : Nat) := let c := C.getD j #[]; total (fun k => c.getD k 0 * p.getD k 0) 64 0 % prime h
  let value (i : Nat) := if i < 128 then dot (148 + i) else
    if i < 128 + S.np then power (prime h) 24 1 z (exponent S (i - 128)) % prime h else dot (i - 128 - S.np)
  (List.range m).map fun w => (value (2 * w) + 2 ^ 32 * value (2 * w + 1)).toUInt64

/-- The digest at height 2 d and index i, with the columns k and k'. -/
def low (k k' : Nat × Array (Array Nat)) : Nat → Nat → List UInt64
  | 0, i => hash salt 1 S.dom (half S R n k 0 i S.m0 ++ half S R n k' 1 i S.m1)
  | d + 1, i => hash salt 1 (S.dom + 1) ((List.range 4).flatMap fun j => low k k' d (4 * i + j))

/-- The digest at height 2 (d + 3) and index i. -/
def high : Nat → Nat → List UInt64
  | 0, i => low S R n salt (shared R n 0 (64 * i)) (shared R n 1 (64 * i)) 3 i
  | d + 1, i => hash salt 1 (S.dom + 1) (if d < 4 then (List.range 4).flatMap fun j => high d (4 * i + j)
      else (spread (fun j => high d (4 * i + j)) (List.range 4)).flatten)

/-- The hash of the words before the cap and the cap. -/
def root : List UInt64 := hash salt 0 0x1d (S.pre ++ (spread (high S R n salt 6) (List.range 16)).flatten)

end Aggregate.Honest.Reg.Pair
