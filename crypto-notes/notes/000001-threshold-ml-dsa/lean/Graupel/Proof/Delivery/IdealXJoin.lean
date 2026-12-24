import Common.Regularity.Proof.Ring
import Graupel.Proof.Delivery.IdealJoin
open Common
/-! # Graupel: the tail of the second part under the draw of the ideal game -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

variable {n : ℕ} {S : Finset Party} (k : Fin 7)
theorem narrow_draw {δn : ℝ} (hN : NarrowTail n δn) (hn : #S ≤ n) :
    chance drawLaw (fun d => ∃ jc ∈ d.pick,
      ¬ ∀ i, |narrowClear S (nonce (plainBlock d.φ) k) d.u' jc.2 d.s (_root_.Common.image d.A d.s) i| ≤ narrowRoom) ≤ δn := by
  obtain ⟨s₀, hs₀⟩ := testedKey.support_nonempty
  have δn0 : 0 ≤ δn := (chance_nonneg _ _).trans (hN S k s₀ 0 hn hs₀)
  have e := chance_map drawLaw (fun d => (d.s, d.A, d.φ, d.pick, d.u'))
    (fun x => ∃ jc ∈ x.2.2.2.1, ∃ i, narrowRoom < |narrowClear S (nonce (plainBlock x.2.2.1) k) x.2.2.2.2 jc.2 x.1 (_root_.Common.image x.2.1 x.1) i|)
  simp only [not_forall, not_le]
  rw [← e, drawLaw_narrow]
  unfold chance
  refine ENNReal.toReal_le_of_le_ofReal δn0 (bind_le _ _ _ _ fun s hs => bind_le _ _ _ _ fun A _ => ?_)
  rw [PMF.toOuterMeasure_map_apply]
  have z := hN S k s A hn hs
  change chance narrowLaw _ ≤ δn at z
  unfold chance at z
  rw [← ENNReal.ofReal_toReal (outer_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal z
theorem chance_false {α : Type} (p : PMF α) : chance p (fun _ => False) = 0 := by
  unfold chance; simp

end Graupel.Luck.Ideal
