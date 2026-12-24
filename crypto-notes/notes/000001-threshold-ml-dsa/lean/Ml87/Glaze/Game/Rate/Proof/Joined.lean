import Ml87.Glaze.Game.Statement.KeyRateJoined
-- A copy of `Glaze.Game.Rate.Proof.Joined` at the constants of ML-DSA-87.
/-! # The bound in print at a proved rate -/
namespace Glaze.Game.Rate

theorem atRate_of (h : Printed) {ρ : Row} {Δ : Dealer ρ} {r : ℝ} (k : ∀ R, Δ.Sound R → Δ.OnRows → R ≤ r) : Δ.AtRate r := by
  intro rot rules heavy Γ C n Qr U j A sp cu ct tot B
  have e := k n.R sp.dealer sp.sized
  refine (h Γ C n Qr U j A sp cu ct tot).trans ?_
  have : (0 : ℝ) ≤ max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513) := le_max_of_le_left (by positivity)
  gcongr
theorem printedAtRate_of (h : Printed) (k : RateKept) : PrintedAtRate :=
  ⟨fun p hp => ⟨fun L => atRate_of h fun R s _ => k.2.2.1 p hp _ R s (k.2.1 _ _ L) fun _ => rfl,
    fun Δ keep one => atRate_of h fun R s _ => k.2.2.1 p hp Δ R s keep one⟩,
   fun p hp => ⟨fun L => atRate_of h fun R s => k.2.2.2 p hp _ R s (k.2.1 _ _ L), fun Δ keep => atRate_of h fun R s => k.2.2.2 p hp Δ R s keep⟩⟩
end Glaze.Game.Rate
