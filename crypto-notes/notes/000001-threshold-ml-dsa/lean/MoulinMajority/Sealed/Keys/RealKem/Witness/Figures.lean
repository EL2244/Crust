import MoulinMajority.Sealed.Keys.RealKem.Witness
import MoulinMajority.Sealed.Keys.Witness.Quantum
import MoulinMajority.Sealed.Keys.Proof.Secret
import MoulinMajority.Proof.ManyKeys.Hop
import MoulinMajority.StandardKem.Proof.Step
/-! # The figures, and the parts of the term of the KEM -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem
open Classical Finset Function Common Common.Threshold Common.Hop
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
theorem figures : Figures := by
  obtain ⟨G, n, k, f, r, a⟩ := roomy_quantum
  have x : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).hideX 1 (own G (2 ^ 54)) (1 / 2 ^ 256) = 1 / 2 ^ 47 := by
    dsimp only [Gains.quantum]
    rw [show ((1 : ℕ) : ℝ) * ((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 256) = (1 / 2 ^ 48) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have e : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).hideE 1 (own G (2 ^ 54)) (1 / 2 ^ 256) ≤ 1 / 2 ^ 120 := by
    dsimp only [Gains.quantum]; unfold own; rw [n]; norm_num
  have l := floors_hold.2.2 G (2 ^ 64) (own G (2 ^ 54)) (2 ^ 54)
  refine ⟨G, n, k, f, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold slips secrets; rw [n]; norm_num
  · unfold slips secrets; rw [n]; norm_num
  · unfold slips secrets; rw [n]; norm_num
  · unfold rootTerm'; rw [x]; refine le_trans ?_ (add_le_add l le_rfl); norm_num
  · unfold rootTerm'; rw [x]; refine le_trans (add_le_add r le_rfl) ?_; norm_num
  · unfold addedTerm'; refine le_trans (add_le_add a e) ?_; norm_num
theorem parts : Parts := fun _ _ _ _ _ _ _ _ => rfl
theorem summed : Summed := fun G K W _ named win m A => by
  have := ManyKeys.summed G (kit K G m) ((solver K named W win).run A)
  simpa only [advantage, kit, id, Finset.filter_true] using this
theorem toStandard : ToStandard := fun G K W _ named win m A e ε h => by
  have := StandardKem.many_of ManyKeys.summed G (kit K G m) ((solver K named W win).run A) e ε fun c l j _ => h c l j
  rw [show spread K = StandardKem.spread K from rfl]
  simpa only [advantage, kit, id, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using this
end MoulinMajority.Sealed.Keys.RealKem
