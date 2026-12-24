import MoulinTracked.Statement.Rejection
/-! # The rejection theorem for a nonce from a table of four rows

This nonce has no public signs. Each coordinate first takes a weighted sum of 14 signs, where 3 bits pick one of four
rows of weights. A Hadamard matrix of order 84,480 mixes these values, and each result takes one more sign. A block
serves 30 attempts. The variance is that of Moulin's nonce. The bound charges `min n Q` blocks, for `n` blocks and at most `Q` uses. -/
noncomputable section
namespace MoulinTracked.Table
open Common Finset Moulin MoulinTracked.Rejection
open scoped ENNReal

/-- The randomness of one coordinate before mixing: 14 signs and 3 bits. -/
abbrev Source := (Fin 14 → Bool) × (Fin 3 → Bool)
def rows : Fin 4 → Fin 14 → ℤ :=
  ![![-639, -730, 166, 93, 579, -476, -371, -731, -1011, -148, -64, -272, 304, 148],
    ![124, -499, -573, 258, 343, 678, -905, -678, -474, -1811, -503, 450, -257, -679],
    ![-344, 230, 1057, 2000, 1124, -344, 320, 680, -461, 648, -305, -180, -347, -165],
    ![997, 687, 848, 687, 998, 686, -369, 848, 996, 558, -848, 475, -765, 995]]
/-- The bits pick the rows with probabilities 1/2, 1/4, 1/8 and 1/8. -/
def Source.value (ω : Source) : ℤ :=
  ∑ k, rows (if !ω.2 0 then 0 else if !ω.2 1 then 1 else if !ω.2 2 then 2 else 3) k * sign (ω.1 k)

/-- The conference matrix of order `p + 1`, from the squares modulo a prime `p` that is 1 modulo 4. -/
def conference (p a b : ℕ) : ℤ :=
  if a = b then 0 else if a = 0 ∨ b = 0 then 1
  else if (List.range p).any fun k => k * k % p == (a + p - b) % p then 1 else -1
/-- Paley's second Hadamard matrix, of order `2 (p + 1)`. -/
def paley (p r c : ℕ) : ℤ :=
  conference p (r / 2) (c / 2) * (if r % 2 = 1 ∧ c % 2 = 1 then -1 else 1) +
    if r / 2 = c / 2 then (if r % 2 = 0 ∧ c % 2 = 0 then 1 else -1) else 0
/-- The mixer: the Kronecker product of Paley's matrices of orders 220 and 12 and Sylvester's matrix of order 32. -/
def mixer (r c : Fin 84480) : ℤ :=
  paley 109 (r / 384) (c / 384) * paley 5 (r % 384 / 32) (c % 384 / 32) *
    if ones (r.val % 32 &&& c.val % 32) 5 % 2 = 0 then 1 else -1

/-- The randomness of a block: the last sign of each coordinate, and its source. -/
abbrev Block := (Fin 84480 → Bool) × (Fin 84480 → Source)
/-- The 84,480 coordinates of a block. -/
def Block.mixed (β : Block) (g : Fin 84480) : ℤ := sign (β.1 g) * ∑ h, mixer g h * (β.2 h).value
/-- The nonce of attempt `j`, and the variance of Moulin's game. The public part of a block is empty. -/
def source : Rejection.Source Unit Block 30 where
  nonce _ β j := (fun k => β.mixed ⟨2816 * j + k, by omega⟩, fun k => β.mixed ⟨2816 * j + 1280 + k, by omega⟩)
  variance := 472433829120
  split := 160

/-- The bound of Rényi order 512. Each of `min n Q` blocks costs a factor below `1 + 2^-62` under the root and adds less
than `2^-198`, and each use costs a factor below `1 + 2^-60` under the root. -/
def General : Prop := Bounded source 0.06273 ∞ (fun n Q ε =>
  ((1 + 227 / 2 ^ 70) ^ min n Q * (1 + 495 / 2 ^ 69) ^ Q) ^ (1 / 512 : ℝ) * ε ^ (511 / 512 : ℝ) +
    (min n Q : ℕ) * (101 / 2 ^ 205)) fun _ _ => True
/-- The bound in numbers, for up to `c` uses on any number of blocks. The numbers follow from the general form. -/
def Numbers (c : ℕ) (C e : ℝ≥0∞) : Prop :=
  Bounded source 0.06273 ∞ (fun _ _ ε => C * ε ^ (511 / 512 : ℝ) + e) fun _ Q => Q ≤ c
/-- **The rejection theorem** for this nonce. -/
def Claim : Prop := General ∧ Numbers (2 ^ 60) (10024 / 10000) (1 / 2 ^ 138) ∧
  Numbers (2 ^ 64) (1039 / 1000) (1 / 2 ^ 134) ∧ Numbers (97 * 2 ^ 58) (1058 / 1000) (1 / 2 ^ 133)
end MoulinTracked.Table
