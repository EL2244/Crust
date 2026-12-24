import RobustTables.Proof.Rate.Plan
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Shifts
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.TableBounds
import MoulinTables.Witness.Shares
import Common.Tools.Given

/-! # The worth of a nonce -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal
namespace Worth

theorem gain_le (p : Profile) (s x : Pair) (c : Chal) : gain p s x c ≤ 1 := by
  refine ENNReal.ofReal_le_one.2 ?_
  have top : Honest.kept .three (widest p.seeds) (logRatio .three (shift c s) x) ≤ Real.exp 0.5322 := by
    unfold Honest.kept
    split_ifs
    · exact (min_le_right _ _).trans (Real.exp_le_exp.2 (by linarith [Honest.level_three, Honest.bits_pos 14]))
    · exact (Real.exp_pos _).le
  have a : (1 - 0.066525 : ℝ) ^ 8 ≤ Real.exp (-0.066525) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-0.066525 : ℝ)]) _
  rw [← Real.exp_nat_mul] at a
  have b : (0.563 : ℝ) ≤ Real.exp (-0.5322) := le_trans (by norm_num) (a.trans (Real.exp_le_exp.2 (by norm_num)))
  have e : Real.exp (-0.5322) * Real.exp 0.5322 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (0.5322 : ℝ), Honest.kept_nonneg .three (widest p.seeds) (logRatio .three (shift c s) x)]
theorem worth_le (p : Profile) (s x : Pair) : worth p s x ≤ 1 := mean_le_one _ (gain_le p s x)

/-- Some value of the hash gives an admitted challenge. -/
theorem some_admitted : ballLaw.toOuterMeasure {c | Admitted c} ≠ 0 := by
  intro z
  have h := Witness.challengesPass
  rw [← mean_ind] at z h
  rw [ballLaw, Common.mean_map'] at z
  have := (h.trans (mean_ind_mono _ fun _ _ e => e.2)).trans_eq z
  norm_num at this
theorem fit_of {c : Chal} (h : c ∈ (given ballLaw Admitted).support) : Fit c := by
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (support_given_subset h)
  exact ⟨given_passes some_admitted h, sampleInBall_abs _, sampleInBall_sum _⟩

/-- The first value that passes among independent draws has the law of a draw that passes. -/
theorem first_law {β : Type} (μ : PMF β) (t : β → Prop) (n : ℕ) : ∃ κ : ℝ≥0∞, ∀ f : β → ℝ≥0∞,
    mean (each n fun _ => μ) (fun v => (((List.finRange n).map v).find? fun c => decide (t c)).elim 0 f) = κ * mean μ fun c => if t c then f c else 0 := by
  induction n with
  | zero => exact ⟨0, fun f => by simp [each]⟩
  | succ n ih =>
    obtain ⟨κ, hκ⟩ := ih
    refine ⟨1 + mean μ (fun c => ind (¬ t c)) * κ, fun f => ?_⟩
    have cons (a : β) (v : Fin n → β) : (List.finRange (n + 1)).map (Fin.cons a v : Fin (n + 1) → β) = a :: (List.finRange n).map v := by
      rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_succ]; rfl
    simp only [each, mean_bind', mean_pure', cons]
    rw [add_mul, one_mul, mul_assoc, ← mean_mul_const, ← mean_add]
    refine mean_congr _ fun a _ => ?_
    by_cases h : t a
    · simp [h, mean_const, ind]
    · simp only [List.find?_cons, h, decide_false, if_false, ind, not_false_eq_true, if_true, one_mul, zero_add]
      exact hκ f
end Worth
open Worth

theorem worths : Worths := fun p s ok h1 h2 hk => by
  have hm := ok.sizes.2.1
  refine ⟨gain_le p s, ?_, fun x => ?_, fun r c φ ch fit small => ?_⟩
  · unfold worth
    rw [mean_comm]
    refine le_mean _ fun c hc => ?_
    have hν := shifts s c h1 h2 hk (fit_of hc)
    calc _ ≤ ENNReal.ofReal 0.563 * .ofReal 0.999 := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ ≤ mean Row.three.table fun x => .ofReal 0.563 * .ofReal (Honest.kept .three (widest p.seeds) (logRatio .three (shift c s) x)) := by
          rw [mean_mul]; exact mul_le_mul_right (Honest.mean_kept tableBounds .three hν (Honest.widest_le hm)) _
      _ ≤ _ := mean_mono _ fun x _ => by rw [← ENNReal.ofReal_mul (by norm_num)]; exact le_rfl
  · obtain ⟨κ, hκ⟩ := first_law ballLaw Admitted 16
    simp only [pickLaw, Common.mean_map', firstAdmitted]
    rw [hκ, hκ, ← mul_mean_given, ← mul_mean_given, mean_const]; rfl
  · have hν := shifts s ch h1 h2 hk fit
    simp only [Hidden.law, mean_bind', mean_pure']
    rw [mean_unif_prod]
    exact le_mean _ fun a _ => Honest.pass_at (verdict coinTail knownErrors) hm fit hν (nonceOf s r c) (by simp only [nonceOf]; abel) φ small a

end RobustTables.Rate
