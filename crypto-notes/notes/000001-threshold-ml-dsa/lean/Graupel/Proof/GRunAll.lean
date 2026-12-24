import Graupel.Proof.GRunGame
noncomputable section
namespace Graupel.Proof.Run
open Function Mldsa.LawG.Lb Graupel.Proof.Games Common
open scoped ENNReal

theorem to_real {x y : ℝ≥0∞} {c eps θ θ' : ℝ} {n : ℕ} (hy : y ≠ ⊤) (hc : 0 ≤ c) (he : 0 ≤ eps) (h0 : 0 ≤ θ) (h1 : 0 ≤ θ')
    (h : x ≤ .ofReal c ^ θ * y ^ θ' + n * .ofReal eps) : x.toReal ≤ c ^ θ * y.toReal ^ θ' + n * eps := by
  have a : ENNReal.ofReal c ^ θ * y ^ θ' ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h0 ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg h1 hy)
  have b : (n : ℝ≥0∞) * .ofReal eps ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, b⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add a b, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal he, ENNReal.toReal_natCast]

theorem runBound : RunBound := by
  intro C E ι Ξ Ω V _ _ _ _ _ _ Y S ρ A act slot W blk π shot shot' a s0 σ eps inj mem h1 h2 law hw ok r r' ha h0 hσ he G B
  obtain ⟨tree, fit, e⟩ := exists_tree (C := C) S act π inj mem h1 h2 law (B ()) 0 [] ∅
    ⟨Nat.zero_le _, le_rfl, Nat.zero_le _, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨x, -, hx, ex⟩ := chance_eq C E shot B
  obtain ⟨y, top, hy, ey⟩ := chance_eq C E shot' B
  have := tree_bound G ok fit
  rw [drawn_eq S hw, drawn_eq S hw, Fintype.card_fin] at this
  have a1 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 ha
  rw [hx, hy]
  refine to_real top (by positivity) he (by positivity) (div_nonneg (sub_nonneg.2 a1) (by positivity)) ?_
  rw [ex.trans (e A shot r [] rfl), ey.trans (e A.simulated shot' r' [] rfl)]
  exact this
end Graupel.Proof.Run
