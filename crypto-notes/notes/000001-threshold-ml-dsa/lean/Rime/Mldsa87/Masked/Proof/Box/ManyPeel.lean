import Rime.Mldsa87.Masked.Proof.Box.ManyLawCompare
open Common.Hop.Moment
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Finset Function Shared.Games Common Filter Topology
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {φ : Figures} {y top b : ℝ}

theorem charges_peel (H : φ.HoldsMasked ρ y top) (hb : 1 < b) :
    Charges ρ W φ .ideal .peeled b 0 0 (b * (most ρ W * Real.log φ.e)) := by
  have he := H.common.e.1
  have l0 := Real.log_nonneg he
  have c0 : 0 ≤ b * (most ρ W * Real.log φ.e) := by positivity
  refine ⟨hb, ⟨le_rfl, le_rfl, by simpa using c0⟩, fun A _ => ((moment_same hb _).trans ex_zero.symm).le,
    fun A N c w _ _ _ => ((moment_same hb _).trans ex_zero.symm).le, fun k g _ key mu C h h0 _ h2 N w _ => ?_⟩
  refine (avg_mono_on (g := fun _ => ex _) fun o _ => ?_).trans (Hop.avg_const _ _).le
  unfold one
  rcases pickOn k.g ρ.hidden key mu C o with _ | p
  · exact (moment_same hb _).le.trans (ex_zero.ge.trans (ex_mono c0))
  · refine (moment_map hb _ _ _ 1).trans ((plan_peel hb (one_le_pow_of_one_le' (ENNReal.one_le_ofReal.2 he) h)
      (H.peel k.A g h h0 _ w)).trans ?_)
    rw [← ENNReal.ofReal_pow (by linarith), ex_log (by positivity), Real.log_pow]
    exact ex_mono (by gcongr)
theorem le_of_orders {p c q : ℝ} (h : ∀ b : ℝ, 1 < b → p ≤ c * q ^ (1 - 1 / b)) : p ≤ c * q := by
  have t : Tendsto (fun b : ℝ => 1 - 1 / b) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have u := ((Real.continuousAt_const_rpow' (a := q) (b := 1) one_ne_zero).tendsto.comp t).const_mul c
  rw [Real.rpow_one] at u
  exact ge_of_tendsto u ((eventually_gt_atTop 1).mono h)
theorem peels : Peels := fun ρ W C' φ y top B weak _ _ H => by
  refine le_of_orders fun b hb => (compare C' (charges_peel H hb) weak B).trans (le_of_eq ?_)
  have he : 0 < φ.e := one_pos.trans_le H.common.e.1
  congr 1
  rw [← Real.exp_log (pow_pos he _), Real.log_pow]
  congr 1; push_cast; field_simp; ring
end Rime.Mldsa87.MaskedForm.Core.Many
