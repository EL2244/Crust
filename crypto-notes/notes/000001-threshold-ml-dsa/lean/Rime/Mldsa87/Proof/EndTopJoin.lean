import Common.Hops.Proof.On
import Common.OracleGames.Proof.Chains
import Common.Tools.Prog
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
theorem near_le {a b b' x e : ℝ} (ha : 0 ≤ a) (h : Near a b x e) (hb : b ≤ b') : a ≤ (√(b' + e) + x) ^ 2 :=
  chains.2.2.2 a b' x e ha (chains.2.2.1 a b b' x x e e (by linarith) le_rfl h)
theorem ends_of (G : Given) (stops : Stops) (plants : Plants) (guards : Guards) (keys : Keys) (flips : Flips) (solves : Solves) :
    Ends := by
  intro ρ T Cn _ _ O B h hT p₀ p₁ v g N hv hp hg hN
  have pt := plants ρ T Cn O B h hT p₀ p₁ v g N hv hp hg hN
  have gd := guards ρ T Cn O B h hT p₀ p₁
  have r := (G.fig.1 ρ h 2 le_rfl).grid.2.1
  have unset := near_le (chance_nonneg _ _) (pt false .unset).1 ((gd false .planted .unset).1.trans (solves ρ T Cn O B h hT p₀ p₁))
  have back := near_le (chance_nonneg _ _) (pt false .given).2 ((flips ρ T Cn O B h hT p₀ p₁).trans
    (mul_le_mul_of_nonneg_left unset (div_nonneg zero_le_one (by linarith))))
  have key := keys ρ T Cn O B h hT p₀ p₁
  have a := (gd true .planted .given).1
  have b := (gd false .planted .given).2
  exact (stops ρ T Cn O B h hT p₀ p₁ v g N hv hp hg hN).trans (add_le_add (near_le (chance_nonneg _ _)
    (pt true .given).1 (by linarith)) le_rfl)
end Rime.Mldsa87.Ideal
