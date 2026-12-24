import Ml87.Common.Ladder.Statement.Plant
import Ml87.Nilas.Statement.Coordinator
import Ml87.Nilas.Statement.Rows
import Fips204.Statement.Algorithms
/-! # The constants of the copies are those of ML-DSA-87

`Constants` computes the numbers that it lists from `Fips204.ml87`, the row of Table 1 of FIPS 204. `Ml87.agrees` holds the verifier, with
`τ`, `λ`, `β`, `γ₂` and `ω`, to the standard on bytes. Other numbers are held by reading alone: the limit of 75 hints where the tests of the
games and the coordinator write it out, the coordinator's own bound on `z`, 64 bytes of `c~` and largest charge, the counts 1,088, 1,792,
2,048 and 3,840 of bytes and coefficients, the rounding that both sets share, and what the appendix of `specs/nilas.md` gives (the
rows, the bounds of the public test, the 550 units under which a key retires, and the context of vouches). -/
noncomputable section
namespace Ml87
open Common ShortLived Classical
open Fips204 (ml87 d)
/-- The bound of SelfTargetMSIS. -/
def zeta : ℕ := max (ml87.gamma1 - ml87.beta) (2 * ml87.gamma2 + 1 + 2 ^ (d - 1) * ml87.tau)
/-- The shape of the matrix, the distribution of a stock key, the bounds of MSIS and SelfTargetMSIS, and the limit on the hints of
identity keys. -/
def Problems : Prop :=
  Mat = (Fin ml87.k → Fin ml87.l → Fin 256 → Fq) ∧
  Stock.key = (do pure (← boxInt ml87.l (-ml87.eta) (2 * ml87.eta), ← boxInt ml87.k (-ml87.eta) (2 * ml87.eta))) ∧
  (∀ W : World, W.mlwe87 = W.mlwe Stock.key ∧
    W.msis87 = W.msis (2 * (ml87.gamma1 - ml87.beta - 1)) (4 * ml87.gamma2 + 2) ∧ W.stmsis87 = W.stmsis zeta zeta ∧
    ∀ full L, W.euf87 full L = (W.mldsa full Stock.key L ml87.omega).euf W.env) ∧
  ∀ L, Nilas.stock L = World.rom.mldsa false Stock.key L ml87.omega
/-- The length of the commitment hash, and the nonce and tests of the stock signer. -/
def Signs : Prop := ∀ (Q : Type) (R : Q → Type) (hash : Bytes → Prog Q R Out) (mu : Bytes),
  (∀ w1, challengeOf hash mu w1 = do
    let ct := take (ml87.lambda / 4) (← hash (mu ++ w1Encode w1)); pure (ct, sampleInBall (← hash ct))) ∧
  ∀ ω A s, Stock.attempt hash ω A s mu = do
    let y := modq (← sample (boxInt ml87.l (1 - ml87.gamma1) (2 * ml87.gamma1 - 1)))
    let (ct, c) ← challengeOf hash mu (highBits (A.app y))
    let z := y + scale c (modq s.1)
    let r := A.app y - scale c (modq s.2)
    let ct0 := scale c (modq (low (image A s)))
    let h := makeHint (-ct0) (r + ct0)
    pure (if size (centred z) < ml87.gamma1 - ml87.beta ∧ size (lowBits r) < ml87.gamma2 - ml87.beta ∧
      size (centred ct0) < ml87.gamma2 ∧ weight h ≤ ω then some ⟨ct, z, h⟩ else none)
/-- The slack of a charge, the largest charge, the caps on sessions, one row of the public test for each row, and the shift of a
planted key, which is the widest that the bound of SelfTargetMSIS has room for. -/
def Charges : Prop :=
  (∀ c j, charge c j = ((re c j).natAbs + (ml87.tau / 2 + 1)) ^ 2 + ((im c j).natAbs + (ml87.tau / 2 + 1)) ^ 2) ∧
  worst = (ml87.tau ^ 2 + 2) * 2 ^ 32 ∧ (∀ w ∈ rows, w.cap = w.B / ml87.tau) ∧ rows.map (·.tMax) = Nilas.testRows.map (·.1) ∧
  ∃ g : ℕ, Ladder.wideShift = boxInt ml87.l (-g) (2 * g) ∧
    ml87.gamma1 - ml87.beta - 1 + ml87.tau * g ≤ zeta ∧ zeta < ml87.gamma1 - ml87.beta - 1 + ml87.tau * (g + 1)
def Constants : Prop := Problems ∧ Signs ∧ Charges
end Ml87
