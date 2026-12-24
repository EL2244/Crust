import RimeCapped.Levers.Statement.Constants
import RimeCapped.Proof.Top.Table
import Common.Tools.Ratio
/-! # Few tables give few fit challenges, and a residue of 64 bytes is nearly uniform -/
noncomputable section
namespace RimeCapped.Levers.Outer
open Classical Finset Function Real Common RimeCapped.Outer
open scoped ENNReal
set_option exponentiation.threshold 600
variable {ρ : Row}
attribute [local irreducible] Ball sampleInBall

theorem fitShare_le_one : fitShare ρ ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _)
/-- A uniform value of H gives a challenge that is not fit with a chance of at most 1 - p_fit + 2^-400. -/
theorem unfit_le : Rime.Constants.chance (unif Out) (fun o => ¬ ρ.Fits (sampleInBall o)) ≤ .ofReal (1 - fitShare ρ + 1 / 2 ^ 400) := by
  have hB : (0 : ℝ) < #Ball := Nat.cast_pos.2 Ball_nonempty.card_pos
  have h := event_le_add_excess ballLaw (PMF.uniformOfFinset Ball Ball_nonempty) {c | ¬ ρ.Fits c}
  rw [excess_comm, ballLaw, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_add (sub_nonneg.2 fitShare_le_one) (by positivity)]
  refine add_le_add (le_of_eq ?_) (excess_ballLaw.trans (le_of_eq ?_))
  · rw [PMF.toOuterMeasure_uniformOfFinset_apply, fitShare, fits, one_sub_div hB.ne', ENNReal.ofReal_div_of_pos hB, ENNReal.ofReal_natCast,
      ← Nat.cast_sub (card_filter_le _ _), ENNReal.ofReal_natCast]
    congr 2
    refine Nat.eq_sub_of_add_eq' ?_
    convert card_filter_add_card_filter_not (s := Ball) ρ.Fits
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
/-- The share of the inputs whose values meet E seldom falls under m. -/
theorem tail_low {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [DecidableEq α] [Fintype (α → β)] (E : β → Prop) {p l : ℝ} (m : ℝ)
    (hp : Rime.Constants.chance (unif β) (¬ E ·) ≤ .ofReal p) (p0 : 0 ≤ p) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    mean (unif (α → β)) (fun f => ind ¬ m ≤ ((unif α).toOuterMeasure {x | E (f x)}).toReal) ≤
      .ofReal (exp (Fintype.card α * p * (l + l ^ 2) - l * (Fintype.card α * (1 - m)))) := by
  have t := Rime.Constants.tail (α := α) (¬ E ·) (Fintype.card α * (1 - m)) hp p0 l0 l1
  rw [Rime.Constants.chance, ← mean_ind] at t
  refine (mean_ind_mono _ fun g _ hg => ?_).trans t
  have c0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have e := Rime.Constants.chance_unif fun x : α => E (g x)
  rw [Rime.Constants.chance] at e
  rw [e, ENNReal.toReal_ofReal (by positivity), not_le, div_lt_iff₀ c0] at hg
  have c := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := (univ : Finset α)) fun x => E (g x))
  rw [Nat.cast_add, card_univ] at c
  refine lt_of_lt_of_eq (b := (#{x | ¬ E (g x)} : ℝ)) (by linarith) (by congr!)
theorem few_uneven (h : 1 / 2 ^ 11 ≤ fitShare ρ) : mean (unif (Seed → Out)) (fun g => ind ¬ Even ρ g) ≤ .ofReal (1 / 2 ^ 249) := by
  have p1 := fitShare_le_one (ρ := ρ)
  have low := tail_low (α := Seed) (fun o : Out => ρ.Fits (sampleInBall o)) (l := 1 / 2 ^ 87) ((1 - 1 / 2 ^ 74) * fitShare ρ) unfit_le
    (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 400 by positivity]) (by positivity) (by norm_num)
  have num (p : ℝ) (h : 1 / 2 ^ 11 ≤ p) : exp (2 ^ 384 * (1 - p + 1 / 2 ^ 400) * (1 / 2 ^ 87 + (1 / 2 ^ 87) ^ 2) -
      1 / 2 ^ 87 * (2 ^ 384 * (1 - (1 - 1 / 2 ^ 74) * p))) ≤ 1 / 2 ^ 250 := by
    rw [show 2 ^ 384 * (1 - p + 1 / 2 ^ 400) * (1 / 2 ^ 87 + (1 / 2 ^ 87) ^ 2) - 1 / 2 ^ 87 * (2 ^ 384 * (1 - (1 - 1 / 2 ^ 74) * p)) =
      -(2 ^ 223 * p - 2 ^ 210 * (1 - p) - (1 / 2 ^ 103 + 1 / 2 ^ 190)) by ring]
    exact Rime.Constants.exp_neg_le 250 (by push_cast; nlinarith)
  rw [show (Fintype.card Seed : ℝ) = 2 ^ 384 from Rime.Constants.card_seed] at low
  replace low := low.trans (ENNReal.ofReal_le_ofReal (num _ h))
  refine (mean_mono _ fun g _ => (ind_mono not_and_or.1).trans (ind_or_le ..)).trans ?_
  rw [mean_add]
  refine (add_le_add few_unbalanced low).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The chance that n uniform bytes have the residue u modulo k. -/
theorem bytes_le (n : ℕ) (k : ℕ+) (u : Fin k) : ((fun d : Fin n → Fin 256 => Fin.ofNat k (∑ i, (d i).val * 256 ^ i.val)) <$> unif _) u ≤
    .ofReal (1 / (k : ℕ) + 1 / 256 ^ n) := by
  have count : #{d : Fin n → Fin 256 | Fin.ofNat k (∑ i, (d i).val * 256 ^ i.val) = u} ≤ 256 ^ n / k + 1 := by
    rw [← card_range (256 ^ n / k + 1)]
    refine card_le_card_of_injOn (fun d => (finFunctionFinEquiv d).val / k) (fun d _ => ?_) fun d hd d' hd' e => ?_
    · exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (finFunctionFinEquiv d).2.le)))
    · have m := congrArg Fin.val (((mem_filter.1 hd).2).trans (mem_filter.1 hd').2.symm)
      simp only [Fin.val_ofNat, ← finFunctionFinEquiv_apply] at m
      refine finFunctionFinEquiv.injective (Fin.ext ?_)
      rw [← Nat.div_add_mod (finFunctionFinEquiv d).val k, ← Nat.div_add_mod (finFunctionFinEquiv d').val k, m]
      exact congrArg (fun v : ℕ => (k : ℕ) * v + (finFunctionFinEquiv d').val % k) e
  have e := Rime.Constants.chance_unif fun d : Fin n → Fin 256 => Fin.ofNat k (∑ i, (d i).val * 256 ^ i.val) = u
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply]
  refine (le_of_eq e).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by congr!)) ((Nat.cast_le (α := ℝ)).2 count |>.trans ?_)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_div_mul_cancel (by positivity), one_div_mul_eq_div]
  exact add_le_add (Nat.cast_div_le.trans (le_of_eq (by norm_num))) le_rfl
/-- A residue modulo k ≤ 2^12 has at most 1 + 2^-500 times the uniform chance. -/
theorem residue_le {k : ℕ+} (hk : (k : ℕ) ≤ 2 ^ 12) : RatioLe (.ofReal (exp (1 / 2 ^ 500))) (residue k) (unif (Fin k)) := fun u => by
  have k0 : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.2 k.pos
  have k1 : ((k : ℕ) : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hk
  refine (bytes_le 64 k u).trans ?_
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos k0, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)))
  rw [add_mul, one_mul, one_div, add_comm]
  refine add_le_add ?_ le_rfl
  rw [← div_eq_mul_inv, le_div_iff₀ k0]
  calc _ ≤ 1 / 256 ^ 64 * (2 ^ 12 : ℝ) := by gcongr
    _ = _ := by norm_num
end RimeCapped.Levers.Outer
