import LowerBounds.Resharing.Bytes.Main
/-! # Stock keys meet the premises on own keys -/
noncomputable section
namespace LowerBounds.Resharing.Bytes
open Common Common.Ladder

/-- One late party with a stock key: a uniform seed and matrix, and a secret from the standard's distribution. -/
def oneKey : PMF (OwnKeys 1) := (unif (Rho × Mat)).bind fun a => Stock.key.map fun s _ => (a, s)

/-- **Witness.** A stock key has a short secret and a uniform matrix. -/
theorem stockKeyFits : (∀ k ∈ oneKey.support, ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4) ∧
    ∀ i, oneKey.map (fun k => (k i).1.2) = unif Mat := by
  refine ⟨fun k hk i => ?_, fun i => ext_mean fun g => ?_⟩
  · obtain ⟨a, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
    exact key_short s hs
  · simp only [oneKey, mean_map, mean_bind, mean_const]
    exact mean_snd g

end LowerBounds.Resharing.Bytes
