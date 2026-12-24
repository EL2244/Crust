import ExactSeeds.SlotRuns.Proof.HonestTop
import ExactSeeds.Main
/-! Honest parties on slots sign. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal

theorem nodeChance_nonneg {Γ : Profile} (G : Engine Γ) : 0 ≤ G.nodeChance := by unfold nodeChance; positivity
theorem signs : Signs := fun H E Γ G ρ C cap a s x known points l k g F valid plus hk hg hc hk' hg' most => by
  let X : Setup := ⟨H, Γ, G, ρ, C, cap, 1, a, s, F.valid, valid, plus, one_pos, fun _ => Fintype.card_pos⟩
  refine Coupled.statDist_le (mul_nonneg k.cast_nonneg (nodeChance_nonneg G)) ?_
  rw [ENNReal.ofReal_mul k.cast_nonneg, ENNReal.ofReal_natCast]
  exact Trial.coupled_outcome X E known points fun μ =>
    Trial.near_sign (Y := ⟨X, E, μ, known, points⟩) F hk hg hc ⟨hk', hg', hk'.trans most, hg'.trans most⟩
theorem stockLoop : StockLoop := fun H E Γ G ρ C cap a s x known points l k g F valid plus hk hg hc hg' most => by
  rw [← ExactSeeds.completes_loop H Γ ρ C cap a s x k g F hk hg hc]
  exact signs H E Γ G ρ C cap a s x known points l k g F valid plus hk (hk.trans_le hg) hc (hg.trans hg') hg' most
theorem signsCarried : SignsCarried := fun H E Γ G ρ C cap a s x known later points l l' F valid plus carry hc most => by
  let X : Setup := ⟨H, Γ, G, ρ, C, cap, 1, a, s, F.valid, valid, plus, one_pos, fun _ => Fintype.card_pos⟩
  exact Coupled.statDist_le (nodeChance_nonneg G) (Trial.coupled_outcome X E known points fun μ =>
    Trial.near_carried (Y := ⟨X, E, μ, known, points⟩) F carry hc most later)
end ExactSeeds.SlotRuns.Proof
