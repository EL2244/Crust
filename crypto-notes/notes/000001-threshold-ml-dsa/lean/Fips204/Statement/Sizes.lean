import Fips204.Statement.Lattices
import Fips204.Statement.DerivedQuantum
/-! # The size of the losses at every admitted bound

LossSize and QuantumSize hold at the least bounds of Appendix C. An implementation may choose larger bounds on the loops,
and the claims here give the same figures for each such choice within the premises of Derived. Some lower limit on SampleInBall
is needed: with 120 bytes the loss passes 1 (Fips204.Witness.lowerLimit). The limit on RejNTTPoly serves matrixFails alone, and
no figure here needs the lower limit on the signer's passes, so these claims say nothing on how often the signer answers. -/
set_option autoImplicit false
noncomputable section
namespace Fips204
open Common.Ladder

/-- The bounds that Appendix C allows and the premises of Derived admit: 221 to 256 bytes for SampleInBall, 481 to 1,024
bytes for RejBoundedPoly, 298 or more turns of RejNTTPoly, and 814 to 13,107 passes of the signer. SampleInBall's bound counts
bytes. Table 3's other limit for it, 121 turns of its inner loop, is not modelled, and code that uses it is not covered. -/
def Bound.Admitted (b : Bound) : Prop := Bound.least.Le b ∧ b.ball ≤ 256 ∧ b.bounded ≤ 1024 ∧ b.tries ≤ 13107

/-- **The loss is small, classical forgers.** For at most 2^128 calls of H and 2^64 requests, the loss of Derived is at most
the chance that ExpandA passes its bound under G, plus 2^-126. The whole loss of FromLattices adds the chance of an irregular
matrix, under the same figure. A larger bound does not raise the chance that ExpandA passes it. -/
def LossSizeAbove : Prop := ∀ (G : Bytes → ℕ → Fin 256) (b : Bound) (qH qS : ℕ), b.Admitted → qH ≤ 2 ^ 128 → qS ≤ 2 ^ 64 →
  loss G b qH qS b.tries ≤ matrixFails G b + 1 / 2 ^ 126 ∧
  (stockLoss b.tries qH qS - 1 / 2 ^ 395 + irregular G b) + loss G b qH qS b.tries ≤
    irregular G b + matrixFails G b + 1 / 2 ^ 126 ∧
  matrixFails G b ≤ matrixFails G Bound.least
/-- **The two terms are small, quantum forgers.** For d q ≤ 2^128, h ≤ 2^128 and N ≤ 2^64, the outer term of DerivedQuantum is
at most 2^-62, and the inner one at most the chance that ExpandA passes its bound under G, plus 2^-126. -/
def QuantumSizeAbove : Prop := ∀ (G : Bytes → ℕ → Fin 256) (b : Bound) (q d h N : ℕ), b.Admitted →
  d * q ≤ 2 ^ 128 → h ≤ 2 ^ 128 → N ≤ 2 ^ 64 → outer q d N ≤ 1 / 2 ^ 62 ∧ inner G b q d h N ≤ matrixFails G b + 1 / 2 ^ 126
/-- The least bounds, the bounds (256, 481, 336, 1,000) of the Rust code beside these proofs, and the largest ones are admitted. -/
def Admits : Prop := Bound.least.Admitted ∧ Bound.Admitted ⟨256, 481, 336, 1000⟩ ∧ ∀ n ≥ 298, Bound.Admitted ⟨256, 1024, n, 13107⟩
end Fips204
