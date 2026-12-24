import Aggregate.Circuit.Statement.Shake
/-! # SHAKE128, RejNTTPoly and the seeds of ExpandA

SHAKE128 and CoeffFromThreeBytes are those of note 000014. `RejNTTPoly` is Algorithm 30 of FIPS 204 with a count of the
refused draws. Section 3 of specs/unregistered-keys.md bounds that count,
and the block circuit of section 4 computes the coefficients. -/

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit Aggregate.Circuit.Rounds

/-- The function G of FIPS 204, section 3.7, on a bit string. -/
@[irreducible] def shake128 (M : List Bool) (ℓ : ℕ) : List Octet := Seal.wrap <| Lib.octets (Standards.Fips204.SHAKE128 M (8 * ℓ) (ℓ := ℓ))

/-- CoeffFromThreeBytes, Algorithm 14 of FIPS 204. -/
@[irreducible] def coeffFromThreeBytes (b0 b1 b2 : Octet) : Option ℕ :=
  (Standards.Fips204.CoeffFromThreeBytes (.ofFin b0) (.ofFin b1) (.ofFin b2)).map (·.val)

/-- This is draw number `i`, counted from 0, of the loop of RejNTTPoly (FIPS 204, Algorithm 30, lines 5 and 6). It applies
`coeffFromThreeBytes` to bytes 3 i, 3 i + 1 and 3 i + 2 of the output of SHAKE128 on `seed`. The value `none` marks a
refused draw. -/
def draw (seed : List Octet) (i : ℕ) : Option ℕ :=
  let s := shake128 (bytesToBits seed) (3 * (i + 1))
  coeffFromThreeBytes (s.getD (3 * i) 0) (s.getD (3 * i + 1) 0) (s.getD (3 * i + 2) 0)

/-- This is the loop of RejNTTPoly (FIPS 204, Algorithm 30, lines 4 to 11), with a bound on the turns left, the list `a`
of kept coefficients and the count `n` of refused draws as arguments. While `a` has fewer than 256 entries, a turn
takes draw number `a.length + n`, and it appends the value to `a` or adds 1 to `n`. The loop returns `a` and `n` once
`a` has at least 256 entries, and `none` if the turns run out first. -/
def rejLoop (seed : List Octet) : ℕ → List ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, a, n => if a.length < 256 then none else some (a, n)
  | fuel + 1, a, n =>
    if a.length < 256 then
      match draw seed (a.length + n) with
      | some c => rejLoop seed fuel (a ++ [c]) n
      | none => rejLoop seed fuel a (n + 1)
    else some (a, n)

/-- This says that RejNTTPoly (FIPS 204, Algorithm 30) on `seed` ends, returns the coefficients `a`, and refuses exactly
`n` draws before it keeps the 256th. It holds if `rejLoop`, started from the empty list and the count 0, returns `a`
and `n` for some bound on the turns. It sets no limit on the number of draws. -/
def RejNTTPoly (seed : List Octet) (a : List ℕ) (n : ℕ) : Prop := ∃ fuel, rejLoop seed fuel [] 0 = some (a, n)

/-- This is the seed from which ExpandA samples the matrix entry at row `r` and column `s` (FIPS 204, Algorithm 32, line
3). It is `ρ`, then `s` as one byte, then `r` as one byte. -/
def seedOf (ρ : List Octet) (r s : ℕ) : List Octet := ρ ++ integerToBytes s 1 ++ integerToBytes r 1

end Aggregate.Circuit.Unregistered
