import Common.MLDSA
/-! # The nonce of Moulin

The parties cannot sample a discrete Gaussian cheaply in MPC, so they build a nearly Gaussian integer vector from
random signs and bits. Each coordinate first takes a value of a small symmetric distribution, made from 14 signs and
7 bits with one multiplication. A Hadamard matrix of order 11,264 mixes these values, and each result takes one more
sign. The 11,264 results form a block, which serves four attempts of 2,816 coordinates each: 1,280 that mask
`c s₁` and 1,536 that mask `c s₂`. -/
noncomputable section
namespace Moulin
open Common Finset

/-- A bit read as a sign. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

/-- The randomness of one coordinate before mixing: 14 signs and 7 bits. -/
abbrev Source := (Fin 14 → Bool) × (Fin 7 → Bool)
def weightA : Fin 14 → ℤ :=
  ![3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430]
def weightB : Fin 14 → ℤ := ![102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440]
/-- The value `a + b n`, where `a` and `b` are half of two weighted sums of the signs and `n` counts the set bits.
Both sums of weights are even, so the halves are exact. -/
def Source.value (ω : Source) : ℤ :=
  (∑ k, weightA k * sign (ω.1 k)) / 2 + (∑ k, weightB k * sign (ω.1 k)) / 2 * ∑ k, if ω.2 k then 1 else 0

/-- The number of set bits among the `k` lowest bits of `x`. -/
def ones : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, k + 1 => x % 2 + ones (x / 2) k
/-- Paley's Hadamard matrix of order 44, from the squares modulo 43. -/
def paley (a b : ℕ) : ℤ :=
  if a = b ∨ a = 0 then 1 else if b = 0 then -1
  else if (List.range 43).any fun k => k * k % 43 == (b + 43 - a) % 43 then 1 else -1
/-- The mixer: the Kronecker product of Paley's matrix of order 44 and Sylvester's matrix of order 256. -/
def mixer (r c : Fin 11264) : ℤ :=
  paley (r.val / 256) (c.val / 256) * if ones (r.val % 256 &&& c.val % 256) 8 % 2 = 0 then 1 else -1

/-- The randomness of a block: the last sign of each coordinate, and its source. It is drawn uniformly. -/
abbrev Block := (Fin 11264 → Bool) × (Fin 11264 → Source)
/-- The 11,264 coordinates of a block. -/
def Block.mixed (β : Block) (g : Fin 11264) : ℤ := sign (β.1 g) * ∑ h, mixer g h * (β.2 h).value
/-- The part of a block's vector that attempt `j` uses, shaped like a key `(s₁, s₂)`. -/
def slice {S : Type} (x : Fin 11264 → S) (j : Fin 4) : Vec 5 S × Vec 6 S :=
  (fun k => x ⟨2816 * j + k, by omega⟩, fun k => x ⟨2816 * j + 1280 + k, by omega⟩)
/-- The nonce `x` of attempt `j` of a block. -/
def Block.nonce (β : Block) (j : Fin 4) : Pair := slice β.mixed j

/-- `σ_x²`, the exact variance of each coordinate of the nonce. -/
def variance : ℕ := 472433829120
end Moulin
