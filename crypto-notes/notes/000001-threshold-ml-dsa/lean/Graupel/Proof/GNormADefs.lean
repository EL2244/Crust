import Graupel.Proof.GNormAData
import Graupel.Proof.GNormSpec

open Finset
open scoped Nat

namespace Mldsa.LawG.At120.Hl4

def val (t : ℕ × ℕ) : ℚ := ((t.1 * 2 ^ t.2 : ℕ) : ℚ) / 2 ^ 2800
def g1 (L : List (ℕ × ℕ)) (i : ℕ) : ℚ := val (L.getD i (0, 0))
def g2 (L : List (List (ℕ × ℕ))) (r i : ℕ) : ℚ := g1 (L.getD r []) i

def bq (r j : ℕ) : ℚ := if j = 0 then 1 else r * ((2 * j - 1)‼ : ℚ) * ((r : ℚ) / 20480) ^ j

def B4q (p r : ℕ) (E : ℕ → ℚ) (J : ℕ) : ℚ :=
  ∑ D ∈ range (J + 1), Num.k1 p ^ (J - D) * ((2 * J).descFactorial (2 * D) : ℚ) * bq r (J - D)
    * ((r : ℚ) / 20480) ^ (2 * D) * E D

def AOK : Prop := 1 ≤ g2 aT 0 0 ∧
  ∀ r ∈ range 20, ∀ j ∈ range 41, ∑ i ∈ range (j + 1), ubq i * g2 aT r (j - i) ≤ g2 aT (r + 1) j

def KOK (p J : ℕ) (kk : List (ℕ × ℕ)) : Prop :=
  ∀ m ∈ Icc 2 J, (m : ℚ) * Num.k2 p m / ((2 * m)! : ℚ) ≤ g1 kk m

def EOK (J R : ℕ) (kk : List (ℕ × ℕ)) (eT : List (List (ℕ × ℕ))) : Prop :=
  ∀ r ∈ Icc 1 R, 1 ≤ g2 eT r 0 ∧ ∀ D ∈ Icc 1 J,
    (20480 / r : ℚ) * ∑ m ∈ Icc 2 D, g1 kk m * g2 eT r (D - m) ≤ D * g2 eT r D

def SOK (p : ℕ) (T : Finset (ℕ × ℕ)) (eT sT : List (List (ℕ × ℕ))) : Prop :=
  ∀ x ∈ T, g2 aT x.1 x.2 * B4q p x.1 (g2 eT x.1) x.2 ≤ g2 sT x.1 x.2 ^ 2

def tot (T : Finset (ℕ × ℕ)) (sT : List (List (ℕ × ℕ))) : ℚ :=
  ∑ x ∈ T, (((20480).descFactorial x.1 / (x.1)! : ℕ) : ℚ) * g2 sT x.1 x.2

end Mldsa.LawG.At120.Hl4
