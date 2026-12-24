import MoulinMajority.Counted.ForgeryNumbers
import MoulinMajority.Counted.Kept.Forgery
/-! # Kept states: the numbers of the costs for unforgeability, and the ratios

The places under 128 have the numbers of ForgeryNumbers. A ratio is what an event costs the adversary and the
reduction together, in tenths of what it costs the adversary, at g = 148,000 units and addresses of at most 125 bits.
Where one permutation serves several events, the ratios less 10 tenths add up, and no row gives these sums. A pick
among kept states has the ratio 86, from twice 6,064 wires beside the adversary's 1,600. -/
open MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Numbers
namespace MoulinMajority.Counted.Kept.Numbers
open MoulinMajority
open MoulinMajority.Counted (Caps)

/-- The numbers of takes at kind j, for ML-KEM, MLWE and SelfTargetMSIS. -/
def step : ℕ → ℕ → List ℕ
  | 2, 0 => [11, 2] | _, 0 => [7, 1] | _, 1 => [] | _, 2 => [7, 1] | 0, 3 => [13, 1] | _, 3 => [1717, 2] | _, _ => [7, 1]
/-- The numbers of ends at kind j, for the same three. -/
def finish : ℕ → ℕ → List ℕ
  | 0, 0 => [6530, 1, 0, 0, 0, 1, 1, 19, 0, 0, 0, 0, 2879, 0, 1] | _, 0 => [11180, 0, 1, 0, 0, 1, 1, 18, 129, 1731, 2, 1, 3842, 960, 1]
  | 0, 1 => [26980, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 25920, 0, 2] | _, 1 => [154650, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 66240, 0, 2]
  | _, 2 => [4810, 1, 0, 0, 0, 1, 1, 22]
  | 0, 3 => [12450, 0, 1, 0, 0, 1, 1, 42, 0, 0, 0, 0, 3927, 0, 1] | _, 3 => [19290, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1]
  | _, _ => [6590, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]
def kept (i j : ℕ) : ℕ := if j < 138 then (step i (j / 2 - 64)).getD (j % 2) 0
  else if j < 144 ∨ 224 ≤ j then 0 else (finish i (j / 16 - 9)).getD (j % 16) 0
def c (i j : ℕ) : ℕ := if j < 128 then Forgery.Numbers.c i j else kept i j
variable (c : ℕ → ℕ) (j k : ℕ)
/-- The ratio k bounds a block that is taken in. -/
def Step : Prop := 20 * takes c 148000 j ≤ (k - 10) * 148000
/-- The ratio k bounds the end of a query, at each part read and each length under 2^32 bits. -/
def End : Prop := ∀ a ≤ 125, ∀ w ≤ 1081 * (j - 2 + 1), (j = 1 → w = 257) → ∀ ℓ < 2 ^ 32, ∀ p,
  20 * ends c a 148000 j w ℓ p ≤ (k - 10) * 148000 * max 1 p
/-- The ratio k bounds a query on strings of u, v and w bytes that the adversary pays whole. -/
def Whole : Prop := ∀ a ≤ 125, ∀ u v w, (j < 4 → u = 0) → (j < 3 → v = 0) → (j = 1 → w = 32) → ∀ p,
  20 * units c a 148000 j (8 * (u + v + w) + (j - 2 + 1)) p ≤ (k - 10) * 148000 * (u / 136 + v / 136 + w / 136 + max 1 p)
/-- Each row gives a kind and the ratios for ML-KEM, MLWE and SelfTargetMSIS. -/
def Table (c : ℕ → ℕ → ℕ) (P : (ℕ → ℕ) → ℕ → ℕ → Prop) (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ r ∈ l, P (c 0) r.1 r.2.1 ∧ P (c 1) r.1 r.2.2.1 ∧ P (c 2) r.1 r.2.2.2
/-- The ratios, and the wires that the reduction picks where the adversary picks among kept states. -/
def Ratios (c : ℕ → ℕ → ℕ) : Prop :=
  Table c Step [(0, 31, 31, 51), (2, 31, 31, 31), (3, 31, 51, 51), (4, 31, 31, 31)] ∧
  Table c End [(0, 52, 85, 85), (1, 54, 71, 71), (2, 51, 51, 51), (3, 72, 142, 142), (4, 92, 92, 92)] ∧
  Table c Whole [(0, 51, 53, 50), (1, 57, 69, 69), (2, 51, 51, 51), (3, 73, 142, 142), (4, 92, 92, 92)] ∧
  ∀ i < 3, ∀ j < 5, 1200 + 1600 * c i (129 + 2 * j) + 1088 * (if j = 4 then 3 else 1) ≤ 6064
/-- The rows of ForgeryNumbers, the upkeep with the copies by digests, and the ratios. -/
def Rows : Prop := Forgery.Numbers.Rows ∧
  (∀ x : Caps, ∀ m ∈ [64, 72, 80], x.M ≤ 2 ^ m → ∀ r ∈ [(13, 48), (18, 52)], ∀ g ≤ 2 ^ r.1, ∀ i ∈ [0, 1, 2],
    (g / 1088 + 6) * upkeep x (Numbers.c i) < 2 ^ (m + r.2)) ∧ Ratios Numbers.c
def Claims : Prop := Kept.Claims Numbers.c ∧ Rows
end MoulinMajority.Counted.Kept.Numbers
