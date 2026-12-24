import Moulin.Statement.Test
import Moulin.Statement.Lift
/-! # The two sizes of signer sets

A batch takes its constants from the number of signers. The key and its test are the same for both sizes.
`Moulin.IdealSigner` names a size for each block of nonces. -/
noncomputable section
namespace Moulin
open Common

/-- Up to 40 signers, or 41 to 128. -/
inductive Size | small | large
  deriving DecidableEq
namespace Size
def row : Size → Row | small => .small | large => .large
/-- The lifts `Λ_j = (P - 1)/(2 g_j q)`. -/
def lift₁ : Size → ℕ | small => 196608 | large => 163840
def lift₂ : Size → ℕ | small => 49152 | large => 40960
/-- The dithers of one attempt. -/
def dither (k : Size) : PMF Pair := Moulin.dither k.row.d₁ k.row.d₂
end Size
end Moulin
