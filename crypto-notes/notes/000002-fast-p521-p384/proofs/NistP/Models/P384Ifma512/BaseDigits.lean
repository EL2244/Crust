import NistP.Scalar.Schedule

/-!
# P-384, IFMA on 512-bit registers, `[k]G`: digits and tables

All multiples are of `H = G / 2`.  The signs are the bits of `u = k + offset`.  Lane `l` owns the bits
`l, l + 8, ..`, cut into eight rounds of six teeth.  This file does not import Mathlib.
-/
namespace NistP.Models.P384Ifma512

/-- `(2 ^ 384 - 1 - n) / 2 - 64`. -/
def offset : Nat := 0x1c4e593f05e4691053f2f926dba7ac428989f34a999d6b06

/-- Tooth `t` of round `r` in lane `l`. -/
def tooth (u r l t : Nat) : Bool := u.testBit (8 * (6 * r + t) + l)

/-- The entry: bit `t` is set if tooth `t` agrees with the top tooth. -/
def combEntry (u r l : Nat) : Nat :=
  (List.range 5).foldr (fun t e => (if tooth u r l t = tooth u r l 5 then 1 else 0) + 2 * e) 0

/-- The sign of the round's point: lanes below 7 collect the negative. -/
def plus (u r l : Nat) : Bool := tooth u r l 5 ^^ (l != 7)

/-- The table that is read: round 0 has one table for each sign. -/
def tableOf (u r l : Nat) : Nat := if r = 0 then (if plus u r l then 8 else 0) else r

/-- Whether the entry is negated. -/
def negate (u r l : Nat) : Bool := r != 0 && !plus u r l

/-- The table of round `r`: `256 ^ (6 r + 5) ± 256 ^ (6 r + 4) ± .. ± 256 ^ (6 r)`. -/
def roundTable (r : Nat) : Sched.Table :=
  ⟨2 ^ (8 * (6 * r + 5)), (List.range 5).map fun t => 2 ^ (8 * (6 * r + t))⟩

/-- The nine stored tables of 32 entries: `128 - T₀`, `T₁`, .., `T₇`, `128 + T₀`. -/
def stored : List Sched.Table :=
  [⟨128 - (roundTable 0).top, (roundTable 0).low.map (- ·)⟩] ++ (List.range' 1 7).map roundTable ++
    [⟨128 + (roundTable 0).top, (roundTable 0).low⟩]

/-- The multiple of `H` that round `r` of lane `l` takes. -/
def multiple (u r l : Nat) : Int :=
  let e := (stored.getD (tableOf u r l) default).entry (combEntry u r l)
  if negate u r l then -e else e

end NistP.Models.P384Ifma512
