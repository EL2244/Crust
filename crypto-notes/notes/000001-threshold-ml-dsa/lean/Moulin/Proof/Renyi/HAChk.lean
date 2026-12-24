import Moulin.Proof.Renyi.HAData
import Moulin.Proof.Renyi.HSpec
import Moulin.Proof.Renyi.NumL4Chk

open Finset
open scoped Nat

namespace Moulin.Proof.Renyi.H.Hl4

def val (t : ℕ × ℕ) : ℚ := ((t.1 * 2 ^ t.2 : ℕ) : ℚ) / 2 ^ 2800
def g1 (L : List (ℕ × ℕ)) (i : ℕ) : ℚ := val (L.getD i (0, 0))
def g2 (L : List (List (ℕ × ℕ))) (r i : ℕ) : ℚ := g1 (L.getD r []) i

def bq (r j : ℕ) : ℚ := if j = 0 then 1 else r * ((2 * j - 1)‼ : ℚ) * ((r : ℚ) / 84480) ^ j

def B4q (p r : ℕ) (E : ℕ → ℚ) (J : ℕ) : ℚ :=
  ∑ D ∈ range (J + 1), Num.k1 p ^ (J - D) * ((2 * J).descFactorial (2 * D) : ℚ) * bq r (J - D)
    * ((r : ℚ) / 84480) ^ (2 * D) * E D

def AOK : Prop := 1 ≤ g2 aT 0 0 ∧
  ∀ r ∈ range 20, ∀ j ∈ range 41, ∑ i ∈ range (j + 1), ubq i * g2 aT r (j - i) ≤ g2 aT (r + 1) j

def KOK (p J : ℕ) (kk : List (ℕ × ℕ)) : Prop :=
  ∀ m ∈ Icc 2 J, (m : ℚ) * Num.k2 p m / ((2 * m)! : ℚ) ≤ g1 kk m

def EOK (J R : ℕ) (kk : List (ℕ × ℕ)) (eT : List (List (ℕ × ℕ))) : Prop :=
  ∀ r ∈ Icc 1 R, 1 ≤ g2 eT r 0 ∧ ∀ D ∈ Icc 1 J,
    (84480 / r : ℚ) * ∑ m ∈ Icc 2 D, g1 kk m * g2 eT r (D - m) ≤ D * g2 eT r D

def SOK (p : ℕ) (T : Finset (ℕ × ℕ)) (eT sT : List (List (ℕ × ℕ))) : Prop :=
  ∀ x ∈ T, g2 aT x.1 x.2 * B4q p x.1 (g2 eT x.1) x.2 ≤ g2 sT x.1 x.2 ^ 2

def tot (T : Finset (ℕ × ℕ)) (sT : List (List (ℕ × ℕ))) : ℚ :=
  ∑ x ∈ T, (((84480).descFactorial x.1 / (x.1)! : ℕ) : ℚ) * g2 sT x.1 x.2

set_option maxRecDepth 100000

theorem aOK : AOK := by unfold AOK; decide +kernel
theorem kOK6 : KOK 6 31 kk6 := by unfold KOK; decide +kernel
theorem kOK12 : KOK 12 16 kk12 := by unfold KOK; decide +kernel
theorem kOK30 : KOK 30 9 kk30 := by unfold KOK; decide +kernel
theorem eOK6 : EOK 31 15 kk6 eT6 := by unfold EOK; decide +kernel
theorem eOK12 : EOK 16 8 kk12 eT12 := by unfold EOK; decide +kernel
theorem eOK30 : EOK 9 1 kk30 eT30 := by unfold EOK; decide +kernel
theorem sOK6 : SOK 6 Num.L4.T6 eT6 sT6 := by unfold SOK; decide +kernel
theorem sOK12 : SOK 12 Num.L4.T12 eT12 sT12 := by unfold SOK; decide +kernel
theorem sOK30 : SOK 30 Num.L4.T30 eT30 sT30 := by unfold SOK; decide +kernel
theorem tot6 : tot Num.L4.T6 sT6 ≤ 1 / 2 ^ 46 := by decide +kernel
theorem tot12 : tot Num.L4.T12 sT12 ≤ 1 / 2 ^ 24 := by decide +kernel
theorem tot30 : tot Num.L4.T30 sT30 ≤ 1 / 2 ^ 9 := by decide +kernel

end Moulin.Proof.Renyi.H.Hl4
