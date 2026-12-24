import Common.Tools.GaussTail
import Common.Tools.Given
import Common.Tools.LatticeSum
import Common.Tools.Product
/-! # Key generation: independent draws, and the cut on the rounding of Γ -/
noncomputable section
namespace Graupel.Keygen.Whole.Tie
open Classical Finset Function Common Common.Gauss Common.Lattice Real
open scoped ENNReal
variable {ι κ α β : Type} [Fintype ι] [Fintype κ]

/-! ## Independent draws -/
theorem indep_eq (p : ι → PMF α) : indep p = Subgaussian.pi p := PMF.ext (indep_apply p)
theorem indep_each {n : ℕ} (p : Fin n → PMF α) : indep p = each n p := (indep_eq p).trans (Subgaussian.pi_eq_each p)
theorem indep_bind (p : ι → PMF α) (f : ι → α → PMF β) :
    indep (fun i => (p i).bind (f i)) = (indep p).bind fun y => indep fun i => f i (y i) := by
  simp only [indep_eq, Subgaussian.pi_bind]
theorem indep_map (p : ι → PMF α) (f : ι → α → β) :
    indep (fun i => (p i).map (f i)) = (indep p).map fun y i => f i (y i) := by
  simp only [indep_eq, Subgaussian.pi_map]
theorem shift {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) (u : ι → ℝ) (t : ι → ℤ) :
    indep (fun i => gauss (s i) (u i + t i)) = (indep fun i => gauss (s i) (u i)).map (· + t) := by
  simp only [← gauss_map_add (hs _), indep_map]; rfl
/-- The coordinates in a set S, which κ numbers, may be drawn apart from the others. -/
theorem piece {S : ι → Prop} {number : ι → κ} {back : κ → ι} (hS : ∀ b, S (back b)) (h1 : ∀ b, number (back b) = b)
    (h2 : ∀ g, S g → back (number g) = g) (q : κ → PMF β) (p : ι → PMF β) :
    indep (fun g => if S g then q (number g) else p g) =
      (indep p).bind fun u => (indep q).map fun w g => if S g then w (number g) else u g := by
  have e (g) : (if S g then q (number g) else p g) = (p g).bind fun u => if S g then q (number g) else .pure u := by
    split <;> simp
  simp only [e, indep_bind]
  refine congrArg _ (funext fun u => PMF.ext fun z => ?_)
  rw [PMF.map_apply, tsum_eq_single (z ∘ back), indep_apply, indep_apply]
  swap
  · exact fun w hw => if_neg fun h => hw (funext fun b => by simp [h, hS, h1])
  split
  · next h =>
    rw [← prod_filter_mul_prod_filter_not univ S, prod_eq_one (s := univ.filter fun g => ¬ S g), mul_one]
    · refine prod_bij' (fun g _ => number g) (fun b _ => back b) (by simp) (by simp [hS]) (by simpa using h2)
        (by simp [h1]) fun g hg => ?_
      have hg := (mem_filter.1 hg).2
      rw [if_pos hg, comp_apply, h2 g hg]
    · intro g hg
      have hg := (mem_filter.1 hg).2
      rw [if_neg hg, congrFun h g, if_neg hg, PMF.pure_apply_self]
  · next h =>
    obtain ⟨g, hg⟩ := ne_iff.1 h
    by_cases s : S g
    · exact absurd (by rw [if_pos s, comp_apply, h2 g s]) hg
    · exact prod_eq_zero (mem_univ g) (by rw [if_neg s] at hg ⊢; exact PMF.pure_apply_of_ne _ _ hg)

/-! ## Smoothing factors -/
theorem ratio_le {a ε : ℝ} (h : delta a ≤ ε) (hε : ε ≤ 1 / 3) : (1 + delta a) / (1 - delta a) ≤ exp (3 * ε) := by
  have := delta_nonneg a
  refine le_trans ?_ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith)]
  nlinarith
theorem loss_le {w : ι → ℝ} {a ε : ℝ} (ha : 1 ≤ a) (hw : ∀ i, a ≤ w i) (h : delta a ≤ ε) (hε : ε ≤ 1 / 3) :
    loss w ≤ exp (Fintype.card ι * (3 * ε)) := by
  rw [exp_nat_mul, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun i _ => (div_pos (one_add_delta_pos _) (one_sub_delta_pos (ha.trans (hw i)))).le)
    fun i _ => ratio_le ((delta_antitone (by linarith) (hw i)).trans h) hε
theorem delta_le {s : ℝ} (k : ℕ) (hs : 1 ≤ s) (hk : (k + 1) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * s ^ 2) :
    delta s ≤ 1 / 2 ^ k := by
  have h1 := pi_sq_gt
  have h2 := log_two_lt_d9
  have h3 : 1 ≤ s ^ 2 := by nlinarith
  have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [one_div, ← rpow_natCast, ← rpow_neg two_pos.le]
  apply delta_le_rpow (by linarith) <;> nlinarith
theorem delta_two : delta 2 ≤ 1 / 2 ^ 112 := delta_le 112 (by norm_num) (by norm_num)

/-! ## The cut -/
theorem far (a : ℝ) : mean (gauss 2 a) (fun z => ind (¬ |z - a| ≤ 28)) ≤ .ofReal (2 * exp (-97.999)) := by
  have one (e : ℝ) (he : e ^ 2 = 1) : mean (gauss 2 a) (fun z => ind (28 ≤ e * (z - a))) ≤ .ofReal (exp (-97.999)) := by
    refine (chernoff _ (fun z : ℤ => e * (z - a)) (l := 7) (K := 98.001) (by norm_num) ?_).trans_eq (by norm_num)
    simp only [← mul_assoc]
    refine (mgf_le_centre one_le_two le_rfl a _).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_right (ratio_le delta_two (by norm_num)) (exp_pos _).le).trans ?_
    rw [← exp_add, mul_pow, he]
    exact exp_le_exp.2 (by norm_num)
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun z _ h => ?_) ((mean_ind_or_le ..).trans
    (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
  rcases lt_abs.1 (not_le.1 h) with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)
theorem long (a : Fin 128 → ℝ) : mean (each 128 fun k => gauss 2 (a k))
    (fun z => ind (¬ ∑ k, (z k - a k) ^ 2 ≤ 300 ^ 2)) ≤ .ofReal (exp (-97.999)) := by
  have one (u : ℝ) : mean (gauss 2 u) (fun z => .ofReal (exp (3 / 32 * (z - u) ^ 2))) ≤ .ofReal (exp 2) := by
    rw [mean_exp_eq two_ne_zero four_ne_zero u u 0 _ fun z => by ring]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp 2))
    have h1 := (theta_mem two_pos (by norm_num : (2 : ℝ) ≤ 4) u).2
    have h2 := (theta_mem two_pos le_rfl u).1
    have h3 : delta 2 ≤ 1 / 5 := delta_two.trans (by norm_num)
    have h4 : 0 < √(2 * π) := by positivity
    rw [exp_zero, one_mul, div_le_iff₀ (theta_pos two_pos u)]
    nlinarith
  refine le_trans (mean_ind_mono _ fun z _ h => (not_le.1 h).le) ((chernoff _ (fun z : Fin 128 → ℤ => ∑ k, (z k - a k) ^ 2)
    (l := 3 / 32) (K := (128 : ℕ) * 2) (by norm_num) ?_).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num))))
  have e (z : Fin 128 → ℤ) : ENNReal.ofReal (exp (3 / 32 * ∑ k, (z k - a k) ^ 2)) =
      ∏ k, .ofReal (exp (3 / 32 * (z k - a k) ^ 2)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, mul_sum]
  simp only [e]
  rw [mean_each_prod (fun k => gauss 2 (a k)) fun k z => .ofReal (exp (3 / 32 * (z - a k) ^ 2)), exp_nat_mul,
    ENNReal.ofReal_pow (exp_pos _).le]
  exact (prod_le_pow_card _ _ _ fun k _ => one (a k)).trans_eq (by rw [card_univ, Fintype.card_fin])
theorem le_given {p : PMF α} {test : α → Prop} {x : α} (h : test x) : p x ≤ given p test x := by
  by_cases z : p.toOuterMeasure {x | test x} = 0
  · rw [given_of_null z]
  · rw [given_apply z, if_pos h]
    exact le_mul_of_one_le_right' (ENNReal.one_le_inv.2 (mean_ind p test ▸ mean_ind_le_one p test))
theorem small : 257 * exp (-97.999) ≤ 2 ^ (-133.3 : ℝ) := by
  have h := log_two_lt_d9
  have e : (2 : ℝ) ^ (-133.3 : ℝ) = 2 ^ 8 * exp (-97.999) * exp (97.999 - 141.3 * log 2) := by
    rw [← rpow_natCast, rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_add, ← exp_add]
    congr 1; push_cast; ring
  have := add_one_le_exp (97.999 - 141.3 * log 2)
  have := exp_pos (-97.999)
  rw [e]
  nlinarith
/-- Gaussian values of width 2 without a cut, against values cut at distance 28 that lie near their centres in all. -/
theorem cut (a : Fin 128 → ℝ) {ψ : (Fin 128 → ℤ) → ℝ≥0∞} (hψ : ∀ z, ψ z ≤ 1) :
    mean (indep fun k => gauss 2 (a k)) ψ ≤ mean (each 128 fun k => given (gauss 2 (a k)) fun z => |z - a k| ≤ 28)
      (fun z => if ∑ k, (z k - a k) ^ 2 ≤ 300 ^ 2 then ψ z else 0) + .ofReal (2 ^ (-133.3 : ℝ)) := by
  rw [indep_each]
  refine (mean_le_add_bad _ (B := fun z => (∃ k ∈ univ, ¬ |z k - a k| ≤ 28) ∨ ¬ ∑ k, (z k - a k) ^ 2 ≤ 300 ^ 2)
    (g' := fun z => if ∀ k, |z k - a k| ≤ 28 then if ∑ k, (z k - a k) ^ 2 ≤ 300 ^ 2 then ψ z else 0 else 0) hψ
    fun z _ h => ?_).trans (add_le_add (ENNReal.tsum_le_tsum fun z => ?_) ?_)
  · rw [not_or, not_not] at h
    rw [if_pos fun k => not_not.1 fun c => h.1 ⟨k, mem_univ k, c⟩, if_pos h.2]
  · beta_reduce
    by_cases h : ∀ k, |z k - a k| ≤ 28
    · rw [if_pos h, each_eq, each_eq]
      exact mul_le_mul_left (prod_le_prod' fun k _ => le_given (test := fun z : ℤ => |z - a k| ≤ 28) (h k)) _
    · rw [if_neg h, mul_zero]; exact zero_le
  · refine (mean_ind_or_le ..).trans ((add_le_add ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ _ fun k _ =>
      (mean_each_coord (fun k => gauss 2 (a k)) k fun z => ind (¬ |z - a k| ≤ 28)).trans_le (far (a k)))) (long a)).trans ?_)
    rw [card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (by positivity) (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by rw [nsmul_eq_mul]; push_cast; ring) small)
end Graupel.Keygen.Whole.Tie
