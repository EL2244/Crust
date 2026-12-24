import Common.Tools.Challenge
import Common.Tools.Rounding
import Shared.Games.Plan
open Common

noncomputable section
namespace Shared.Games

theorem solves' : Solves' := by
  intro A tk z h o c w1
  set t1 : Vec 6 Fq := fun i => ((high tk i).val * 2 ^ 13 : Fq) with ht1
  have h0 : size (centred (scale c (tk - t1))) ≤ 49 * 4096 :=
    size_scale_challenge o (size_le_iff.2 fun i => low_short tk i)
  have e : ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk)) =
      ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t1)) + scale c (tk - t1) := by
    rw [scale_sub]; abel
  rw [e]
  refine (size_add _ _).trans ?_
  have h1 : size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t1))) ≤ 523777 :=
    size_le_iff.2 fun k => useHint_near _ _
  omega

end Shared.Games
