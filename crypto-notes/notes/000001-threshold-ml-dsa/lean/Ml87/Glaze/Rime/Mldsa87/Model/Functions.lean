import Ml87.Glaze.Rime.Mldsa87.Model.Verifier
import Rime.Mldsa87.Proof.SampDefs
import Ml87.Glaze.Rime.Model.Functions
-- A copy of `Rime.Mldsa87.Model.Functions`, cut to what is used here, with no constant changed.
/-! # Rime's sampler at ML-DSA-87

The program that turns uniform bytes into 1,792 and 2,048 integers, which `Game/Statement/Fixed` reads for the noise of a nonce. Its steps are those of
`Rime.Mldsa87.Proof.SampDefs` and `Rime.Model.Sampler`, which are not copies. Integers are unbounded, and division rounds down at a positive divisor. How a key gives the
bytes, and constant time, lie outside the model. -/
open Rime.Lemmas.Sampler
namespace Rime.Mldsa87

/-- The 448 blocks of bytes that the sampler reads for one vector: string i is blocks 7i to 7i + 6. -/
abbrev Strings := Fin 448 → Block
/-- Bit p of string i, low bit of each byte first. -/
def Strings.bit (X : Strings) (i p : ℕ) : Bool :=
  if h : i < 64 ∧ p < 7616 then (X ⟨7 * i + p / 8 / 136, by omega⟩ ⟨p / 8 % 136, by omega⟩).val.testBit (p % 8) else false
/-- The program Sample of specs/rime.md, at the sizes of section 2 of specs/rime-variants.md and at the variances v1 and v2 as fractions: 3,840 integers close to discrete Gaussians, with
no rejection loop. It gives none if four or more lanes of one string tie with a threshold. -/
def gaussianSample (v1 v2 : ℕ × ℕ) (X : Strings) : Option Pair :=
  let r := Samp.sampleVec (Strings.bit X) (blk v1.1 v1.2) (blk v2.1 v2.2)
  if r.2 then none else some (fun k => r.1.getD k 0, fun k => r.1.getD (1792 + k) 0)
end Rime.Mldsa87
