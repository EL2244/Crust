import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.WholeTop
import Rime.Mldsa87.Proof.MarkSpec
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Common MeasureTheory
open scoped ENNReal
namespace Rating
variable {E U α : Type} [Fintype E]

omit [Fintype E] in
theorem via_renamed (hit : U → Bool) (D : Prog E (fun _ => Bool) α) :
    (D.via fun x => hit <$> call x) = renamed (V' := fun _ : E => U) id (fun _ => hit) D := by
  induction D with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun u => ih (hit u))
theorem bit (p : PMF Bool) : ∑' a, p a * (if a = true then 1 else 0) = p true := by
  rw [tsum_eq_single true fun b hb => by simp [hb]]; simp
theorem lazy_sum (β : PMF Bool) (D : Prog E (fun _ => Bool) Bool) :
    lazy (fun _ => β) D (fun _ => none) true = ∑ b, fixed b D true * ∏ x, β (b x) := by
  have h := drawn E Bool (fun _ => Bool) (fun _ => β) D fun a => if a = true then 1 else 0
  simp only [bit] at h
  rw [h, lintegral_fintype]
  refine sum_congr rfl fun b _ => congrArg _ ?_
  rw [Measure.infinitePi_singleton_of_fintype]
  exact prod_congr rfl fun x _ => β.toMeasure_apply_singleton _ (measurableSet_singleton _)
theorem other (β : PMF Bool) : (β false).toReal = 1 - (β true).toReal := by
  have h := congrArg ENNReal.toReal β.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add (β.apply_ne_top _) (β.apply_ne_top _), ENNReal.toReal_one] at h
  linarith
theorem lazy_rate (β : PMF Bool) (D : Prog E (fun _ => Bool) Bool) :
    (lazy (fun _ => β) D (fun _ => none) true).toReal = rate (val D) (β true).toReal := by
  rw [lazy_sum, ENNReal.toReal_sum fun b _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.prod_ne_top fun x _ => β.apply_ne_top _)]
  refine sum_congr rfl fun b _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  refine congrArg _ (prod_congr rfl fun x _ => ?_)
  cases b x
  · simpa using other β
  · simp
end Rating
open Rime.Lemmas.OneRound.Mark.Rating in
theorem rated : Rated := by
  refine ⟨fun E U _ ν hit D => ?_, fun M m _ hm => ?_⟩
  · rw [onCells, via_renamed, lazy_renamed (ν := fun _ => ν.map hit) Function.injective_id (fun _ => rfl) D (fun _ => none) _
      fun _ => rfl, lazy_rate]
  · have e : (unif (Fin M)).map (fun u => decide (u.1 < m)) true = ∑ u : Fin M with u.1 < m, (M : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype, sum_filter]
      exact sum_congr rfl fun u _ => by simp
    rw [e, sum_const, Fin.card_filter_val_lt, min_eq_right hm, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp [div_eq_mul_inv]
end Rime.Lemmas.OneRound.Mark
