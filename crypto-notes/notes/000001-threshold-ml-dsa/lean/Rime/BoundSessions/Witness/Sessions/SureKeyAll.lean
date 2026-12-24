import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Model.Sessions
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n}
theorem redraw_passes (hρ : ρ.L = 1) (e : ρ.n = ρ.t) (t : 1 ≤ ρ.t) {y : Pair} (h : ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 →
    (setting ρ W).check i S.1 (shareOf (fun _ => y) i S)) : (setting ρ W).redraw (scaled y) := by
  refine Bool.or_eq_true_iff.2 (.inr ?_)
  let i : Fin ρ.n := ⟨0, by omega⟩
  have k := h i ⟨univ, by simp [e]⟩ (mem_univ _)
  let C : PieceSet (setting ρ W) := ⟨univ.erase i, by simp [e]⟩
  rwa [shareOf, sum_eq_single C (fun D _ n => ?_) (by simp), show (setting ρ W).weight i univ C.1 = 1 by simp [C, hρ, sdiff_erase], one_smul] at k
  have m : i ∈ D.1 := by
    by_contra m
    exact n (Subtype.ext (eq_of_subset_of_card_le (fun j hj => mem_erase.2 ⟨fun q => m (q ▸ hj), mem_univ _⟩) (C.2.trans D.2.symm).le))
  simp [m]
end Rime.BoundSessions.Model.Honest
