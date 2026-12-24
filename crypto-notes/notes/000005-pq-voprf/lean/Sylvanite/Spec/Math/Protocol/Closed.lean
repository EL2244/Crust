import Sylvanite.Spec.Math.Protocol.Final
/-! The cost of a session in terms of the cost of an attempt. -/
open ENNReal
namespace Sylvanite

/-- For `b ≤ 116`, a session costs at most `2^-b` if an attempt costs `u / 2^116`: by the cap on attempts, or
because an attempt fails with probability at most `f / 1000`, so that `k / 1000` bounds the
expected number of attempts. -/
def Suite.Tries (S : Suite) (u b : ℕ) : Prop :=
  S.P.blindTries * u ≤ 2 ^ (116 - b) ∨ ∃ f k : ℕ, S.DummyFails (2 ^ num(digestBits - 24)) (f / 1000) ∧
    10 ^ 6 + (f + 1) * k ≤ 1000 * k ∧ k * u ≤ 1000 * 2 ^ (116 - b) ∧ 16 ≤ b ∧ S.P.blindTries ≤ 32

end Sylvanite
