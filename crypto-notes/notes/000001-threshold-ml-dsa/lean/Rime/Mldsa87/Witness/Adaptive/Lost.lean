import Rime.Mldsa87.Proof.Game.Cut
import Rime.Mldsa87.Witness.Adaptive.Coin
import Rime.Mldsa87.Witness.Adaptive.Holds
import Rime.Mldsa87.Witness.Adaptive.Seize
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common

theorem lost_of (h : Seized) : Lost := by
  intro ρ hρ n W w ps last hC D hD d k least weak e hN hR hq
  obtain ⟨card, one⟩ := (h ρ hρ n W w last D hD d k least weak).2.1 hC hN hR hq
  refine le_antisymm (Hop.chance_le_one _ _) ?_
  exact ((one e).2 ps).symm.trans_le ((printed_le _ _ k least weak d _).trans
    (stronger ρ W _ _ _ k least weak _ (steadies ρ W).1 (by omega)))
theorem reached_of (h : Seized) (m : Controls.Met) : Reached := by
  obtain ⟨ρ, hρ, t, n, all⟩ := m
  obtain ⟨W₀, -, -, -, last₀, -⟩ := all ∅
  obtain ⟨W, hC, w, ps, last, ⟨D, hD⟩, ⟨d⟩⟩ := all (univ.erase W₀.h)
  have eh : W₀.h = W.h := le_antisymm (last _) (last₀ _)
  refine ⟨ρ, hρ, t, n, W, ⟨2 ^ 12, 1, 1, 0, 0, 0⟩, robber ⟨2 ^ 12, 1, 1, 0, 0, 0⟩ D d, fun least weak e => ?_⟩
  have := lost_of h ρ hρ (by omega) W w ps last (eh ▸ hC) D hD d ⟨2 ^ 12, 1, 1, 0, 0, 0⟩ least weak e le_rfl le_rfl le_rfl
  rwa [t] at this
theorem claims_of (h : Seized) (m : Controls.Met) (l : Late) (a : Apart) (r : LateReached) : Claims :=
  ⟨stronger, lost_of h, reached_of h m, l, a, r, coins, bytewise, shown, holds, noted, played⟩
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
