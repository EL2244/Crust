import Rime.Proof.Lemmas.Renyi.NumCheck
import Rime.Proof.Lemmas.Renyi.Resp

open Real

namespace Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.RenyiNumbers (rup rdn le_rup rdn_le affine_le)

structure CP where
  g : ℚ
  sgLo : ℚ
  sgHi : ℚ
  L : ℚ
  a : ℚ
  ε : ℚ
  e1u : ℚ

def expLow (t : ℚ) : ℚ := ∑ k ∈ Finset.range 16, t ^ k / (Nat.factorial k : ℚ)
def expUp1 (x : ℚ) : ℚ := (∑ m ∈ Finset.range 12, x ^ m / (Nat.factorial m : ℚ)) + x ^ 12 * 13 / ((Nat.factorial 12 : ℚ) * 12)
def expLowZ (t : ℚ) : ℚ :=
  if 0 ≤ t then expLow t else
    (1000000000 / 2718281829) ^ ⌊-t⌋₊ / expUp1 (-t - ⌊-t⌋₊)

def cKLo (p : CP) (hi : ℚ) : ℚ := (p.L / hi - hi / 2) * p.sgLo
def cKHi (p : CP) (lo : ℚ) : ℚ := (p.L / lo - lo / 2) * p.sgHi
def cUh (p : CP) (hi : ℚ) : ℚ := rup (1 / cKLo p hi)
def cUl (p : CP) (lo : ℚ) : ℚ := rdn (1 / cKHi p lo)
def cBh (p : CP) (hi : ℚ) : ℚ := hi / p.sgLo
def cC (p : CP) (lo hi : ℚ) : ℚ :=
  rup (1 / (cKLo p hi + p.a * lo)) - cUl p lo + cUh p hi ^ 3 + 15 * cUh p hi ^ 7
    + p.a * cBh p hi * (cUh p hi ^ 2 - 3 * cUl p lo ^ 4 + 15 * cUh p hi ^ 6)
def cC0 (p : CP) (hi : ℚ) : ℚ :=
  cUh p hi ^ 3 + 15 * cUh p hi ^ 7 + p.a * cBh p hi * (cUh p hi ^ 2 + 15 * cUh p hi ^ 6)

structure CP.Sound (p : CP) : Prop where
  g0 : (0 : ℚ) < p.g
  g1 : p.g ≤ 1
  lo : (p.sgLo : ℝ) ≤ √(p.g : ℝ)
  hi : √(p.g : ℝ) ≤ p.sgHi
  sg0 : (0 : ℚ) < p.sgLo
  a0 : (0 : ℚ) ≤ p.a
  ε0 : (0 : ℚ) ≤ p.ε
  ε1 : p.ε < 1
  e1 : Renyi.Resp.e1 (p.ε : ℝ) ≤ p.e1u

end Rime.Lemmas.Hybrids.TN
