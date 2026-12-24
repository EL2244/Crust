import Graupel.Keygen.Quantum.Proof.Tosses.Plan
import Graupel.Keygen.Quantum.Proof.Factors
import Common.OracleGames.Proof.Chains
/-! # The hops give the claim on tosses -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common

theorem claim_of (hides : Hides) (binds : Binds) (defers : Defers) (splits : Splits) (sets : Sets) (settles : Settles) : Claim :=
    fun P A q d h n ⟨Y, _, _, a, b, ha, hb⟩ u few => by
  let Φ : Strings P := ⟨Y, a, b, ha, hb⟩
  have one := hides P Φ A q d h n u few
  have two := (binds P Φ A q d h n u few).trans (add_le_add_left (defers P Φ A) _)
  have split := splits P Φ A q d h n u few
  have three := sets P Φ A q d h n u few
  have four := settles P Φ A n few
  have s₄ := Graupel.Keygen.Quantum.range_nonneg q d (h + 2 * n * (P.N + 2)) (Fintype.card P.Fp)
  unfold root extra
  generalize hv : gains P q d h n = v at *
  have signs : 0 ≤ v.hideE 1 0 (1 / Fintype.card P.Rnd) ∧ 0 ≤ v.freshX 1 0 n (1 / Fintype.card P.M) ∧
      0 ≤ v.freshE 1 0 n (1 / Fintype.card P.M) ∧ 0 ≤ v.collide 1 (n * (P.N + 2)) (1 / Fintype.card P.Fp) := by
    subst hv; simp only [gains, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  obtain ⟨s₁, s₂, s₃, s₅⟩ := signs
  have p₀ : 0 ≤ plain (basicLaw Φ) (drawn Φ) True A := ENNReal.toReal_nonneg
  have p₁ : 0 ≤ plain (factoredLaw Φ) (factored Φ) True A := ENNReal.toReal_nonneg
  have p₂ : 0 ≤ redrawn Φ true n A := ENNReal.toReal_nonneg
  have first := chains.2.2.1 _ _ (plain (basicLaw Φ) (drawn Φ) True A) _ _ _ (v.hideE 1 0 (1 / Fintype.card P.Rnd) +
    v.collide 1 (n * (P.N + 2)) (1 / Fintype.card P.Fp)) (by linarith) le_rfl one
  have second := chains.2.1 _ _ _ _ _ _ _ p₀ (by linarith) (by linarith) s₄ first split
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl
    (chains.2.1 _ _ _ _ _ _ _ p₁ (by linarith) (by linarith) s₂ second three)
end MoulinUnaided.EngineWire.Tosses.Lifted
