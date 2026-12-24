import Ml87.Glaze.Game.Proof.Signing.RangeBack
import Ml87.Glaze.Game.Proof.Signing.Join
-- A copy of `Glaze.Game.Proof.Signing.Range` at the constants of ML-DSA-87.
/-! # The hints are rarely out of range -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.KeyOnly Common.Subgaussian JointTest Classical Real Prem
open Finset hiding image pi
open scoped ENNReal
namespace Range
variable {Γ : Setting} {S : Finset (Party Γ.ρ)} {d : Deal Γ.ρ}

/-- The chance that the three random terms pass the level at some place. -/
def passes (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (w : S → Common.Vec 8 Fq) (c : Chal) : ℝ≥0∞ :=
  mean (noiseAt S d c) fun y => ind (∃ i ∈ univ, level (Γ.row #S) ≤ |∑ l, (frac (w l i) : ℝ) + (scale c (low k.2) i : ℤ) - (y.2 i - (centreAt S d c).2 i)|)
theorem passes_ball (rest : Rested S d) (k) :
    mean onBall (fun c => mean (pi fun _ : S => inside) fun w => passes S k d w c) ≤ .ofReal (2048 * (2 * exp (-19))) := by
  have one (i) := tail_three (proxy_fracs (ι := S) i) (proxy_ball (low k.2) (size_le_iff_abs.1 (size_low_le k.2)) i)
    (s := √(Γ.row #S).T' * (Γ.row #S).dev.2) (r := level (Γ.row #S)) (by linarith [(Accepting.widths rest.row).2.1]) (fun c => (centreAt S d c).2 i) (by
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), dev_total rest.row, Fintype.card_coe, level, ← rest.size]
      exact le_of_eq (by ring))
  refine (mean_mono _ fun c _ => (mean_mono _ fun w _ => mean_ind_exists_le ..).trans_eq (mean_sum ..)).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ _ fun i _ => le_of_eq_of_le ?_ (one i)).trans_eq ?_
  · exact congrArg _ (funext fun c => congrArg _ (funext fun w => mean_around _ (centreAt S d c) i fun y =>
      ind (level (Γ.row #S) ≤ |∑ l, (frac (w l i) : ℝ) + (scale c (low k.2) i : ℤ) - (y - (centreAt S d c).2 i)|)))
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    norm_num
theorem passes_le (rest : Rested S d) (k) :
    mean (pi fun _ : S => inside) (fun w => mean (Common.unif Out) fun o => passes S k d w (sampleInBall o)) ≤ .ofReal 0.000023 := by
  have h := (mean_le_add_excess ballLaw onBall fun c => mean_le_one (pi fun _ : S => inside) fun w =>
    show passes S k d w c ≤ 1 from mean_ind_le_one ..).trans (add_le_add (passes_ball rest k) ((excess_comm ..).trans_le excess_ballLaw))
  rw [ballLaw, Common.mean_map', mean_comm] at h
  refine h.trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have e : exp (-19) ≤ (2.718 ^ 19)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (by simpa using Apart.le_exp 19 0 le_rfl)
  have s : (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 30 := by gcongr <;> norm_num
  exact ENNReal.ofReal_le_ofReal ((add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e zero_le_two) (by norm_num)) s).trans (by norm_num))
theorem pick_le {k : Public} (rest : Rested S d) (rules : (Γ.rules #S).signers = (Γ.row #S).T') (w : S → Common.Vec 8 Fq) (edge : Edged (Γ.rules #S) k (∑ l, cells (w l)))
    (j) {c : Chal} (f : Fit c) : ind (Capped d c) * mean (noiseAt S d c) (fun y =>
      let r := k.1.2.app (modq (offsetVec ((Γ.rules #S).offset k (∑ l, cells (w l))))) + ∑ l, w l + modq (scale c (low k.2 - d.secret.2) - y.2)
      ind ¬ ∀ i, useHint (highBits r i ≠ (Γ.rules #S).high k (∑ l, cells (w l)) j i) (r i) = (Γ.rules #S).high k (∑ l, cells (w l)) j i) ≤ passes S k d w c := by
  by_cases cap : Capped d c
  · rw [ind_pos cap, one_mul]
    exact mean_ind_mono _ fun y _ => not_imp_comm.1 (in_range rest rules w edge j f cap y)
  · rw [ind_neg cap, zero_mul]
    exact zero_le
theorem mean_places {α : Type} [Fintype α] [Nonempty α] {n : ℕ} (g : α → ℝ≥0∞) :
    mean (Common.unif (Fin n → α)) (fun o => ∑ j, g (o j)) = ∑ _j : Fin n, mean (Common.unif α) g :=
  (mean_sum ..).trans (sum_congr rfl fun j _ => JointTest.Proof.mean_unif_place j g)
end Range
open Range

theorem rangeRare : RangeRare := by
  intro Γ S k d rest rules
  have : Nonempty S := Fintype.card_pos_iff.1 (by rw [Fintype.card_coe, rest.size]; exact (rowFacts rest.row).t.1)
  rw [indep_eq_pi]
  refine (mean_le_add_bad _ (B := fun w => ¬ Edged (Γ.rules #S) k (∑ l, cells (w l)))
    (g' := fun w => ∑ _j : Fin 64, mean (Common.unif Out) fun o => passes S k d w (sampleInBall o)) (fun w => mean_le_one _ fun p => ?_) fun w _ edge => ?_).trans ?_
  · cases p with
    | none => exact zero_le
    | some p => exact mul_le_one' (ind_le_one _) (mean_ind_le_one ..)
  · rw [mean_freshly, ← mean_places fun o => passes S k d w (sampleInBall o)]
    refine mean_le _ fun y _ => mean_mono _ fun o _ => ?_
    have f := pickFrom_fit (Γ.rules #S) k y o (∑ l, cells (w l))
    cases e : pickFrom (Γ.rules #S) k y o (∑ l, cells (w l)) with
    | none => exact zero_le
    | some p =>
      have f := f p e
      obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [Option.elim_some]
      dsimp only at f ⊢
      exact (pick_le rest (rules ▸ spec_signers ..) w (not_not.1 edge) j f).trans
        (single_le_sum (f := fun j => passes S k d w (sampleInBall (o j))) (fun _ _ => zero_le) (mem_univ j))
  · rw [mean_sum, Run.Passing.mean_cells fun x => ind ¬ Edged (Γ.rules #S) k x, rules]
    refine (add_le_add (sum_le_card_nsmul _ _ _ fun _ _ => passes_le rest k) (edged_mostly ..)).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Signing
