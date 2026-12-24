import Ml87.Glaze.Centred.Game.Proof.Premises.Grid
import Ml87.Glaze.Centred.Game.Proof.Premises.Shells
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
-- A copy of `Glaze.Centred.Game.Witness.Chances` at the constants of ML-DSA-87.
/-! # Glaze: the four figures can be met on each row and with each rotation -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open ProbabilityTheory Classical JointTest Real Prem
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {R : Rotation}

/-- Masses that fall geometrically from a point on have a finite sum. -/
theorem tsum_from_ne_top (a : ℤ) {f : ℤ → ℝ≥0∞} {C x : ℝ≥0∞} (hC : C ≠ ⊤) (hx : x < 1) (h : ∀ n : ℕ, f (a + n) ≤ C * x ^ n) :
    ∑' v, (if a ≤ v then f v else 0) ≠ ⊤ := by
  rw [← Function.Injective.tsum_eq (g := fun n : ℕ => a + (n : ℤ)) (fun _ _ e => by simpa using e) fun v hv =>
    ⟨(v - a).toNat, by have : a ≤ v := by_contra fun c => hv (if_neg c); simp only; omega⟩]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => (if_pos (by omega)).trans_le (h n))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne')

/-- The ideal mass from any point on is finite. -/
theorem top_from_ne_top (hρ : ρ ∈ rows) {h : ℕ} (h1 : 1 ≤ h) (a : ℤ) : ∑' v, (if a ≤ v then top ρ h v else 0) ≠ ⊤ := by
  have u := Grid.unit_mem.1
  have B := (rowFacts hρ).B.1
  have l : 0 ≤ level combTable := by unfold level; positivity
  have : Nonempty (Fin h) := ⟨⟨0, h1⟩⟩
  refine tsum_from_ne_top a (C := (1 * (1 + 2⁻¹ ^ 200) ^ 2) ^ h * .ofReal (unit * level combTable * exp (h * unit ^ 2 / 24 - a * unit) * 2))
    (x := .ofReal (exp (-unit))) (by rw [Grid.factor_eq]; finiteness) (ENNReal.ofReal_lt_one.2 (exp_lt_one_iff.2 (by linarith))) fun n => ?_
  obtain ⟨e, he, w⟩ := comb_sum (ι := Fin h) (f := fun _ => freeMass ρ.B (chiLaw 257)) (k := 1) (fun _ => 0) (fun _ => ρ.B ^ 2)
    (fun _ => by nlinarith) (fun _ m => by simp only [zero_add, freeMass_chi]; exact .refl _) (a + n)
  have e1 : e ≤ 1 := (le_abs_self e).trans (he.trans (rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)))
  rw [← uncut_eq, Fintype.card_fin, sum_const_zero, zero_add] at w
  refine w.1.trans ?_
  rw [mul_assoc _ (ENNReal.ofReal _), ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul,
    mul_right_comm _ 2, mul_assoc _ (exp _) (exp _), ← exp_add]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul (le_of_eq ?_) (by linarith) ?_ (by positivity))) _
  · congr 2; push_cast; ring
  · have := (abs_le.1 (he.trans (rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)))).1
    linarith

/-- The terms beyond the chain have a finite mass. -/
theorem terms_beyond_ne_top (h n : ℕ) : ∑' v, terms (Set.Ici n) (uncut ρ h) v ≠ ⊤ := by
  have one (s : ℤ) (t : ℕ) : ∑' v : ℤ, uncut ρ h (v - s - t) = 1 := by
    simp only [sub_sub]
    exact ((Equiv.subRight (s + t)).tsum_eq (uncut ρ h)).trans (PMF.tsum_coe _)
  have e (K : ℤ) : ∑' v, (Set.Ici (n : ℤ)).indicator (termAt (uncut ρ h) v) K = if (n : ℤ) ≤ K then 128 * (2 ^ (-(K + 1)) / 128) else 0 := by
    simp only [Set.indicator_apply, Set.mem_Ici]
    split_ifs
    · simp only [termAt]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      simp only [ENNReal.tsum_mul_left, one, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    · exact tsum_zero
  simp only [terms_eq]
  rw [ENNReal.tsum_comm, tsum_congr e]
  refine tsum_from_ne_top n (C := 1) (x := 2⁻¹) ENNReal.one_ne_top (by norm_num) fun k => ?_
  rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num), one_mul, ENNReal.zpow_neg, ← ENNReal.inv_pow, ← zpow_natCast]
  exact ENNReal.inv_le_inv.2 (ENNReal.zpow_le_of_le one_le_two (by omega))

/-- The largest total that cheaters can prove has a bound that reads the row alone. -/
theorem most_le (ρ : Row) : ∃ H : ℤ, ∀ (R : Rotation) C e (ω : Party ρ → Twist R) c, Provable C e ω c → most C e ω c ≤ H := by
  set r : ℤ := ∑ s ∈ range 63, (|lowEnd s| + |highEnd s|)
  have r0 : 0 ≤ r := sum_nonneg fun _ _ => by positivity
  have s0 : 0 ≤ slack := by decide
  refine ⟨∑ _l : Party ρ, (|ρ.half| + ρ.m₀ * (r * 21523360) + slack), fun R C e ω c p => (sum_le_sum fun l hl => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ C) fun _ _ _ => by positivity)⟩
  obtain ⟨x, hx, -, -, -, -, t⟩ := p l hl
  have ends : |lowEnd (x.shell (ω l))| + |highEnd (x.shell (ω l))| ≤ r :=
    single_le_sum (f := fun s => |lowEnd s| + |highEnd s|) (fun _ _ => by positivity) (mem_range.2 (shell_lt ..))
  have at' (f : ℕ → ℤ) (hf : |f (x.shell (ω l))| ≤ r) : scoreAt e ω c l f ≤ |ρ.half| + ρ.m₀ * (r * 21523360) := by
    rw [scoreAt, hx, Option.elim_some, mul_assoc, sub_eq_add_neg, ← mul_neg]
    refine add_le_add (neg_le_abs _) (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
    rw [abs_mul]
    exact mul_le_mul hf t (abs_nonneg _) r0
  exact add_le_add (max_le (at' _ (le_trans (le_add_of_nonneg_right (abs_nonneg _)) ends))
    (at' _ (le_trans (le_add_of_nonneg_left (abs_nonneg _)) ends))) le_rfl

/-- The lack for totals up to `H`, at one value. -/
theorem lack_le (h : ℕ) {hi H : ℤ} (l : hi ≤ H) (lo v : ℤ) :
    lack ρ h hi lo v ≤ 2 * (if ρ.start - H ≤ v then top ρ h v else 0) + terms (Set.Ici ρ.chain) (uncut ρ h) v := by
  have b (n : ℤ) : beyond ρ h n ≤ 1 * uncut ρ h n := by rw [one_mul, uncut, map_fst_bool]; exact le_add_self
  refine add_le_add ?_ (by split_ifs <;> simp)
  split_ifs with a a'
  · rw [two_mul]
    exact add_le_add (terms_subset (Set.subset_univ _) ..)
      (((terms_le b v).trans_eq (one_mul _)).trans (terms_subset (Set.subset_univ _) ..))
  · omega
  all_goals exact zero_le

/-- **The four figures can be met.** -/
theorem chances_met (hρ : ρ ∈ rows) (R : Rotation) : ∃ Z, Chances ρ R Z 1 1 1 := by
  obtain ⟨H, hH⟩ := most_le ρ
  let M (h : ℕ) : ℝ≥0∞ := 2 * ∑' v, (if ρ.start - H ≤ v then top ρ h v else 0) + ∑' v, terms (Set.Ici ρ.chain) (uncut ρ h) v
  have fin : ∑ h ∈ Icc 1 ρ.m, M h ≠ ⊤ := ENNReal.sum_ne_top.2 fun h hh => ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (top_from_ne_top hρ (mem_Icc.1 hh).1 _), terms_beyond_ne_top h ρ.chain⟩
  refine ⟨(∑ h ∈ Icc 1 ρ.m, M h).toReal + 1, ⟨le_add_of_nonneg_left ENNReal.toReal_nonneg, zero_le_one, zero_le_one, zero_le_one⟩,
    fun C h e c h1 h2 _ _ => ?_, fun C h e c _ _ _ _ => ?_, fun κ c _ _ _ => ?_, fun κ => ?_⟩
  · rw [add_sub_cancel_right, ENNReal.ofReal_toReal fin, ENNReal.tsum_prod']
    simp only [weight, ENNReal.tsum_mul_left]
    refine mean_le _ fun ω _ => le_trans ?_ (single_le_sum (f := M) (fun _ _ => zero_le) (mem_Icc.2 ⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩))
    split_ifs with p
    · refine (ENNReal.tsum_le_tsum (lack_le h (hH R C e ω c p) _)).trans_eq ?_
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    · simp
  · exact mean_le _ fun _ _ => mean_le _ fun _ _ => (ind_le_one _).trans_eq ENNReal.ofReal_one.symm
  all_goals exact (PMF.coe_le_one ..).trans_eq ENNReal.ofReal_one.symm

end Glaze.Game.Witness
