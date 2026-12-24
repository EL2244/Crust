import Ml87.Common.MLDSA
-- A copy of `ShortLived.Commit` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Commitments that add, and the public steering of a sum

A party commits to a value `x` under a pad that a hash derives from a fresh opening, and sends the digest with `x + pad`.
Bodies add, so a coordinator sends one sum, and an opening removes one pad from it. A nonce's commitment `Ā y` is first
rounded to `b` bits a coefficient by `enc`, and `dec` reads a sum of such values back. Rotations by `X^g` commute with
`enc`. A public rule then picks one of 16 shifts `X^κ A₁` of the sum that puts its coefficients far from the edges of
HighBits, which lowers the number of hints. -/
noncomputable section
namespace ShortLived
open Common Classical Finset Function

/-- `Enc_b`: each coefficient `w` becomes `round(2^b w/q)` modulo `2^b`. -/
def enc (b : ℕ) (w : Vec 8 Fq) : Pad b := fun i => ((2 ^ (b + 1) * (w i).val + q) / (2 * q) : ℕ)
/-- `Dec_b`: each value `x` becomes `round(q x/2^b)` modulo `q`. -/
def dec {b : ℕ} (x : Pad b) : Vec 8 Fq := fun i => ((2 * q * (x i).val + 2 ^ b) / 2 ^ (b + 1) : ℕ)
/-- The first column `A₁` of the matrix. -/
def column (A : Mat) : Vec 8 Fq := fun c => A c.divNat 0 c.modNat
/-- The score of a candidate: how far its coefficients reach past `γ₂ - R` in LowBits. -/
def score (R : ℤ) (w : Vec 8 Fq) : ℤ := ∑ i, (max (R + |(decompose (w i)).2| - 261888) 0) ^ 2
/-- The shift that the rule picks: the least score among `X^κ A₁` for `κ < 16`, the smallest `κ` on a tie. -/
def pick (R : ℤ) (A : Mat) (W : Vec 8 Fq) : Fin 16 :=
  ((List.finRange 16).argmin fun κ => score R (W + rot κ.val (column A))).getD 0
/-- The high part of the steered sum. -/
def steered (R : ℤ) (A : Mat) (W : Vec 8 Fq) : Vec 8 (ZMod 16) := highBits (W + rot (pick R A W).val (column A))
end ShortLived
