import Common.OracleGames.Proof.Chains
import Rime.Proof.OpenSessions.Spec
noncomputable section
namespace Rime.Sess
open Classical Shared.Games Common
theorem join (h1 : Stores) (h2 : Clashes) (h3 : Onces) (h4 : Backs) (h5 : Pads) (h6 : Parts) (h7 : Renews) (h8 : Boxes)
    (h9 : Streams) : Sessions := by
  intro ℓ W C' c B fit hc v N hv hN n μ D weak
  have a1 := h1 ℓ W C' c B fit hc
  have a2 := h2 ℓ W C' c B fit hc v N hv hN
  have a3 := h3 ℓ W C' c B fit hc
  have a4 := h4 ℓ W C' c B fit hc
  obtain ⟨a, a0, a5, near⟩ := h5 ℓ W C' c B fit hc v N hv hN
  have a6 := h6 ℓ W C' c B fit hc v N hv hN
  have a7 := h7 ℓ W C' c B fit hc
  have a8 := h8 ℓ W C' c B fit hc
  have a9 := h9 ℓ W weak D
  have b := chains.2.2.2 _ _ _ _ a0 (chains.2.2.1 _ _ _ _ _ _ _
    (add_le_add (a6.trans (add_le_add ((a7.trans a8).trans a9) le_rfl)) le_rfl) le_rfl near)
  refine a1.trans (a2.trans ((add_le_add (a3.trans (add_le_add (a4.trans (add_le_add (a5.trans
    (add_le_add b le_rfl)) le_rfl)) le_rfl)) le_rfl).trans (le_of_eq ?_)))
  simp only [n, μ, D, weak]; ac_rfl
theorem bound_of (h : Sessions) : Bound := h
theorem rises : Rises := fun _ _ _ _ _ _ _ _ _ h l => add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) h)
  (add_le_add (Real.sqrt_le_sqrt (add_le_add (add_le_add (add_le_add (add_le_add l le_rfl) le_rfl) le_rfl) le_rfl)) le_rfl) 2)
end Rime.Sess
