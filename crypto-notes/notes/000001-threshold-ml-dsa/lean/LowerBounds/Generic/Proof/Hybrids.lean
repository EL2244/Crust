import LowerBounds.Generic.Statement
import LowerBounds.Exact.Proof.Assemble
/-! # The hybrids of the plainest form

`hyb1` answers with simulated partial signatures from the corrupt shares and the signature, where the shares still come
from the dealer and the ciphertext still holds the keys. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped BigOperators

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

/-- The simulated run with the signer's coins from the PRF key, and its win. -/
def coreRun (B : Forger ρ E) (k : S.Γ.PK × S.Γ.SK) (key : K) (pub : E.Pub) (ct : E.Ct)
    (shC : Fin ρ.N → Fin E.n → ZMod E.P) : Game Prop := do
  let ((m, σ), log) ← (simulationWith ρ E B k.1 pub ct shC).via fun msg =>
    pure (S.signMu k.2 (ρ.prf key (S.rep k.1 msg)) (S.rep k.1 msg))
  pure ((← S.Γ.verify k.1 m σ) ∧ m ∉ log)

/-- The game with simulated answers, real shares and the keys encrypted. -/
def hyb1 (B : Forger ρ E) : Game Prop := do
  let k ← S.Γ.keygen
  let key ← sample (unif K)
  let (pub, dk) ← sample E.keygen
  let ct ← sample (E.enc pub (k.2, key))
  let sh ← sample (deal ρ E.n E.P dk)
  coreRun ρ E B k key pub ct sh

/-- The loss of the flooding. -/
def flood (B' Q : ℕ) : ℝ := Q * ρ.m * ((2 * ρ.N) ^ ρ.N * B' / (2 * ρ.Bsm + 1) : ℝ)

theorem law_true (p : Plain Prop) : (law p True).toReal = Pr' ((fun P : Prop => decide P) <$> p) := by
  show (law p True).toReal = (law ((fun P : Prop => decide P) <$> p) true).toReal
  rw [law_map, PMF.map_apply, tsum_eq_single True ?_]
  · simp
  · intro P hP
    rw [if_neg]
    intro h
    exact hP (eq_true (of_decide_eq_true h.symm))

end LowerBounds.Generic
