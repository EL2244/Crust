import Aggregate.Flat.Statement.Stream

/-!
# A short stream of the flat digest is rare

The verifier refuses a signer whose stream keeps fewer than 8,192 of its 8,211 draws, so this chance costs liveness alone.
The bound is for one stream and is not joined to completeness: `n` keys pay `n 2^-214`, and all 2^64 addresses 2^-150.
-/

namespace Aggregate.Flat.Ring

/-- **Short streams.** A uniform stream is short with a chance of at most 2^-214. -/
def ShortStmt : Prop := Digest.chance ((PMF.uniformOfFintype Stream).map fun x => (read x).isNone) ≤ 2⁻¹ ^ 214

/-- **A known answer.** The first two words of the test stream of section 11 of specs/moraine-flat.md give its first three coefficients. -/
def KnownStmt : Prop := ∀ x : Stream, (x 0).val = 0xe9ccd1cfc4bff627 → (x 1).val = 0xb84081ef6bac1a2c →
  (kept x).take 3 = [1991870772775, 56211334760, 69264464619]

end Aggregate.Flat.Ring
