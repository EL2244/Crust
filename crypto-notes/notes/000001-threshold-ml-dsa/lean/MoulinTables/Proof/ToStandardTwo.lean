import MoulinTables.Statement.Two.ToStandard
import MoulinTables.Proof.ToStandard
/-! # The end term of the form in two rounds, carried on to the standard -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Fips204
open MoulinCores (bits smoothFactor)

theorem endAtStandard (join : FromKeyOnly) : EndAtStandard := fun τ _ C C' Q A q _ _ c =>
  have j := join τ (forger C C' Q A) q c
  ⟨add_le_add j.1 le_rfl, j.2⟩
theorem Run.engineToStandard (size : KeyOnlySize) (ends : EndAtStandard) (bound : Run.UnforgeableOnEngine) (fine : Run.FineCalls) : Run.EngineToStandard := by
  intro τ p F C C' X N P k h h' h'' m b s ε a j hN c signs m' A q y
  obtain ⟨e, counts⟩ := ends τ p C C'.1 N A q (h + 1088 * m') (49 * m') ((fine p F C C' X N h s).1 P ⟨c.1, signs⟩)
  obtain ⟨u, v⟩ := bound p F C C' X N P k h h' h'' m b ε a j hN c
  have z : 0 ≤ endTerm C C'.1 N A (h + 1088 * m') (49 * m') :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _) (bits_pos _).le)
  refine ⟨u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z e (by norm_num))
      (mul_nonneg (pow_nonneg smooth_nonneg _) (Real.exp_pos _).le))),
    v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max e le_rfl) (Real.rpow_nonneg zero_le_two _))), counts, fun a₁ => ⟨fun a₂ => ?_, fun a₂ => ?_⟩⟩
  · have l : q ≤ 2 ^ 128 + 2 ^ 111 := by simp only [q]; omega
    exact ⟨l, step_le size τ l (by norm_num)⟩
  · have l : q ≤ 1888 * 2 ^ 120 := by simp only [q]; omega
    exact ⟨l.trans (by norm_num), step_le size τ l (by norm_num)⟩
end MoulinTables.Two
