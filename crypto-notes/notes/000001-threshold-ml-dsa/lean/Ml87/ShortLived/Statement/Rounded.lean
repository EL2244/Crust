import Ml87.ShortLived.Statement.Game
import Ml87.ShortLived.Commit
-- A copy of `ShortLived.Statement.Rounded` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The signer of Nilas and of range keys

Its commitment is `Enc_b(Ā y)`. The other parties' part of the opened sum is an offset modulo `2^b`; the sum is decoded,
steered by the public rule with the matrix that the offset names (the game's own in an honest run), and `w₁` is its
HighBits. -/
noncomputable section
namespace ShortLived
open Common
/-- The signer whose commitments are rounded to `b` bits a coefficient and whose sums are steered at radius `R`. -/
abbrev rounded (share nonce : PMF Pair) (B cap b : ℕ) (R : ℤ) : Signer :=
  ⟨share, nonce, B, cap, Pad b, Mat × Pad b, enc b, fun o x => steered R o.1 (dec (o.2 + x))⟩
end ShortLived
