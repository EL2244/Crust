import Ml87.Common.Dist
import Common.Projection.Proof.RowBound
import Common.Projection.Proof.Wide
-- A copy of `Common.Projection.Proof.Markov`, cut to what is used here, with no constant changed.
/-! # The projection lemma: Markov's bound over independent rows -/
open scoped BigOperators Real ENNReal

namespace Common.Projection
open Classical

theorem cm_eq_valMinAbs {M : ℕ} (hM : 0 < M) (x : ℤ) : cm M x = (x : ZMod M).valMinAbs := by
  have : NeZero M := ⟨by omega⟩
  have h := ZMod.val_intCast (n := M) x
  rw [ZMod.valMinAbs_def_pos, cm]
  have h2 : 2 * (x % (M : ℤ)) ≤ M ↔ (x : ZMod M).val ≤ M / 2 := by omega
  split_ifs <;> omega

theorem exp_le_prod_theta {a : ℝ} (ha : 0 < a) (Q : ℕ) (hQ : 0 < Q) {κ : Type} [Fintype κ] (w : κ → ℤ) :
    Real.exp (-a * nsq Q w) ≤ ∏ r, theta a Q (w r : ℝ) := by
  unfold nsq
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun r _ => (Real.exp_pos _).le) (fun r _ => theta_ge_cm ha Q hQ (w r))

/-- One row, over any finite index. -/
theorem row_le {ι : Type} [Fintype ι] (M : ℕ) {b : ℝ} (hb : 0 < b) (h4 : 4 * b ≤ M) (v : ι → ℤ) (y : ℤ)
    (hv : b ^ 2 ≤ nsq M v) :
    ∑ r : ι → Fin 4, theta (sc b) M ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ) ≤ 4 ^ Fintype.card ι * rho := by
  let e := Fintype.equivFin ι
  have h := rowBound_of caseC_holds (Fintype.card ι) M b hb h4 (v ∘ e.symm) y (by
    unfold nsq at hv ⊢
    rwa [show ∑ i, ((cm M ((v ∘ e.symm) i) : ℤ) : ℝ) ^ 2 = ∑ i, ((cm M (v i) : ℤ) : ℝ) ^ 2 from
      e.symm.sum_comp (fun i => ((cm M (v i) : ℤ) : ℝ) ^ 2)])
  rw [div_le_iff₀ (by positivity)] at h
  calc _ = ∑ r : Fin (Fintype.card ι) → Fin 4,
        theta (sc b) M ((∑ i, tdec (r i) * (v ∘ e.symm) i + y : ℤ) : ℝ) := by
        refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun r => ?_)
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
        rw [e.symm.sum_comp (fun i => tdec (r i) * v i)]
    _ ≤ _ := by linarith


end Common.Projection
