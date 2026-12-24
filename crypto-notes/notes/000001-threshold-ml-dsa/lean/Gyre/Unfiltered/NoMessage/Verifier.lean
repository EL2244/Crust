import Gyre.Unfiltered.Statement
/-! # Stock verifier and key-generation openings

This module holds the stock ML-DSA-65 verifier, with its limit of 55 hints, and the openings that key generation
makes. -/
open Common Common.Coin
noncomputable section
namespace Gyre.Unfiltered.Stock
open Classical Finset

abbrev Seed := Fin 32 → Fin 256

/-- Counts the entries of the hint vector `h` that are set. -/
def hints (h : Vec 6 Bool) : ℕ := #{k | h k}
/-- Runs Verify_internal (Algorithm 8 of FIPS 204) on the seed `rho`, the matrix `A`, the vector `t` and the forgery `f`.
It also applies the limit on hints that sigDecode enforces. It accepts only if the verifier with no limit on hints
accepts and `f.h` has at most 55 entries set. -/
def verify (rho : Seed) (A : Mat) (t : Vec 6 Fq) (f : Forgery) : Coin.P Bool := do
  pure ((← Unfiltered.verify Coin.call rho A t f) && decide (hints f.h ≤ 55))

/-- Runs key generation on the matrix `A` for three steps. It returns the two openings that key generation makes before
`t`, first the masked squares and then the cubes. It also returns the pair (s1, t) when the run ends with one, and `none`
otherwise. -/
def setup (A : Mat) : Coin.P (List (List Fq) × Option (Vec 5 Fq × Vec 6 Fq)) := do
  let (squares, c) ← next Coin.call (keygen A); let (cubes, c) ← next Coin.call c; let (_, c) ← next Coin.call c
  pure ([squares, cubes], match c with | .ret key => key | _ => none)

end Gyre.Unfiltered.Stock
