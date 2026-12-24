import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.JointTest.Proof.CosetMoment
import Ml87.Glaze.Common.Tools.GaussTail
-- A copy of `Glaze.Game.Proof.Untested.Small` at the constants of ML-DSA-87.
/-! # The first part of a dealt key is short -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Function Classical JointTest Real
open Finset hiding image
open scoped ENNReal
namespace Near
variable {ρ : Row}

theorem rows_width : ∀ ρ ∈ rows, 0 < ρ.α ∧ ρ.α₀.elim (ρ.N.choose (ρ.T - 1) * ρ.α ≤ 130) fun a => 0 < a ∧ a ≤ 130 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Option.elim]
  norm_num [Nat.choose]
theorem rows_first : ∀ ρ ∈ rows, ρ.width.1 = 1 := by decide +kernel
theorem mgf_wide (w : ρ.width.1 = 1) {a : ℝ} (ha : 0 < a) (i : Fin (7 * 256)) (l : ℝ) :
    mean (wide ρ a) (fun y => .ofReal (exp (l * y.1 i))) ≤ .ofReal (exp (l ^ 2 * a / 2)) := by
  simp only [wide, gauss₂, mean_bind', mean_pure', mean_const, w, Rat.cast_one, mul_one]
  rw [Gauss.mean_each_coord _ i fun z : ℤ => .ofReal (exp (l * z))]
  refine (Gauss.mgf_le (by positivity) l).trans_eq ?_
  rw [sq_sqrt ha.le]
theorem mean_at {ι β : Type} [Fintype ι] (p : ι → PMF β) (i : ι) (φ : β → ℝ≥0∞) : mean (indep p) (fun x => φ (x i)) = mean (p i) φ := by
  rw [indep, mean_map]
  exact (Gauss.mean_each_coord _ (Fintype.equivFin ι i) φ).trans (by rw [Equiv.symm_apply_apply])
/-- The key is the sum of the pieces, or the negative of the noise of `u₀`. -/
theorem mean_secret (φ : Pair → ℝ≥0∞) : mean (deal ρ) (fun d => φ d.secret) =
    ρ.α₀.elim (mean (indep fun _ : PieceSet ρ => wide ρ ρ.α) fun s => φ (∑ U, s U)) fun a => mean (wide ρ a) fun e => φ (-e) := by
  have e : mean (deal ρ) (fun d => φ d.secret) = mean (indep fun _ : PieceSet ρ => wide ρ ρ.α) fun s =>
      mean ((ρ.noise ∅).elim (pure 0) fun a => (∑ U with Disjoint U.1 ∅, s U + ·) <$> wide ρ a) fun e => φ (∑ U, s U - e) := by
    refine (mean_bind ..).trans (congrArg _ (funext fun s => (mean_bind ..).trans ?_))
    refine .trans (congrArg _ (funext fun e => mean_pure ..)) ?_
    exact mean_at _ ∅ fun e => φ (∑ U, s U - e)
  rw [e, Row.noise, if_pos rfl]
  cases ρ.α₀ with
  | none => simp only [Option.elim_none, mean_pure', sub_zero]
  | some a => simp only [Option.elim_some, mean_map', disjoint_empty_right, filter_true, sub_add_cancel_left, mean_const]
/-- A coefficient of the key has the variance proxy 130. -/
theorem mgf_secret (h : ρ ∈ rows) (i : Fin (7 * 256)) (l : ℝ) :
    mean (deal ρ) (fun d => .ofReal (exp (l * d.secret.1 i))) ≤ .ofReal (exp (l ^ 2 * 130 / 2)) := by
  obtain ⟨a, b⟩ := rows_width ρ h
  rw [mean_secret fun s => .ofReal (exp (l * s.1 i))]
  generalize ρ.α₀ = o at b
  cases o with
  | none =>
    have b : (ρ.N.choose (ρ.T - 1) : ℝ) * ρ.α ≤ 130 := by exact_mod_cast b
    have e (s : PieceSet ρ → Pair) : ENNReal.ofReal (exp (l * (∑ U, s U).1 i)) = ∏ U, .ofReal (exp (l * (s U).1 i)) := by
      rw [Prod.fst_sum, Finset.sum_apply, Int.cast_sum, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    simp only [Option.elim_none, e]
    rw [Proof.mean_indep_prod _ fun _ (y : Pair) => .ofReal (exp (l * y.1 i))]
    refine (prod_le_pow_card _ _ _ fun _ _ => mgf_wide (rows_first ρ h) (by exact_mod_cast a) i l).trans ?_
    rw [card_univ, Fintype.card_finset_len, Fintype.card_fin, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left b (sq_nonneg l)]
  | some a =>
    have b' : (a : ℝ) ≤ 130 := by exact_mod_cast b.2
    simp only [Option.elim_some, Prod.fst_neg, Pi.neg_apply, Int.cast_neg, mul_neg, ← neg_mul]
    refine (mgf_wide (rows_first ρ h) (by exact_mod_cast b.1) i _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    rw [neg_sq]
    linarith [mul_le_mul_of_nonneg_left b' (sq_nonneg l)]
theorem tail_secret (h : ρ ∈ rows) : mean (deal ρ) (fun d => ind (2 ^ 14 < size d.secret.1)) ≤ .ofReal (1 / 2 ^ 700) := by
  have one (i : Fin (7 * 256)) (e : ℝ) (he : e ^ 2 = 1) :
      mean (deal ρ) (fun d => ind ((2 : ℝ) ^ 14 ≤ e * d.secret.1 i)) ≤ .ofReal (1 / 2 ^ 720) := by
    have m := mgf_secret h i (0.05 * e)
    simp only [mul_assoc] at m
    refine (Gauss.chernoff _ (fun d : Deal ρ => e * d.secret.1 i) (by norm_num) m).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, he, le_div_iff₀ (by positivity), show (2 : ℝ) ^ 720 = exp ((720 : ℕ) * log 2) by rw [exp_nat_mul, exp_log two_pos], ← exp_add,
      exp_le_one_iff]
    push_cast
    linarith [log_two_lt_d9]
  calc _ ≤ mean (deal ρ) fun d => ind (∃ i ∈ univ, (2 : ℝ) ^ 14 ≤ 1 * d.secret.1 i ∨ (2 : ℝ) ^ 14 ≤ -1 * d.secret.1 i) := by
        refine mean_ind_mono _ fun d _ hd => ?_
        obtain ⟨i, hi⟩ := not_forall.1 (mt size_le_iff_abs.2 (not_le.2 hd))
        have : (2 : ℝ) ^ 14 ≤ |(d.secret.1 i : ℝ)| := by exact_mod_cast (not_le.1 hi).le
        exact ⟨i, mem_univ i, by simpa using le_abs.1 this⟩
    _ ≤ ∑ _i : Fin (7 * 256), (.ofReal (1 / 2 ^ 720) + .ofReal (1 / 2 ^ 720)) := (mean_ind_exists_le ..).trans (sum_le_sum fun i _ =>
        (mean_ind_or_le ..).trans (add_le_add (one i 1 (by norm_num)) (one i (-1) (by norm_num))))
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show (2 : ℝ) ^ 720 = 2 ^ 700 * 2 ^ 20 by rw [← pow_add]]
        have : (0 : ℝ) < 2 ^ 700 := by positivity
        generalize (2 : ℝ) ^ 700 = u at this
        rw [← two_mul, mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) this]
        push_cast; linarith
end Near

theorem keySmall : KeySmall := by
  intro ρ h Δ r s
  have p : 0 < ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal :=
    ENNReal.toReal_nonneg.lt_of_ne fun e => by simpa [← e] using s.rate
  have e : ((deal ρ).toOuterMeasure {d | Δ.pass d})⁻¹ = .ofReal r := by
    rw [← ENNReal.ofReal_toReal (event_ne_top (deal ρ) {d | Δ.pass d}), ← ENNReal.ofReal_inv_of_pos p, inv_eq_of_mul_eq_one_right s.rate]
  refine ((ratioLe_given _ _).mean_le _).trans ((mul_le_mul' e.le (Near.tail_secret h)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul' (by positivity), mul_one_div]

end Glaze.Game.Untested.Proof
