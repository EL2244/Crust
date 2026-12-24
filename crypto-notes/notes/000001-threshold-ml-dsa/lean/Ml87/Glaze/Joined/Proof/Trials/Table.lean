import Ml87.Glaze.Joined.Proof.Tools
import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Common.Tools.Ratio
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Joined.Statement.Trials
-- A copy of `Glaze.Joined.Proof.Trials.Table` at the constants of ML-DSA-87.
/-! # The table of the test against the discrete Gaussian -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Real
open Finset hiding image
open scoped ENNReal

/-- One tail of the discrete Gaussian, by a geometric series. -/
theorem tail_one {s : ℝ} (hs : 0 < s) {T : ℕ} (hT : 0 < T) :
    mean (gauss s) (fun x => ind ((T : ℤ) ≤ x)) ≤ .ofReal (exp (-(T : ℝ) ^ 2 / (2 * s ^ 2)) / (s * √(2 * π)) * (1 + s ^ 2 / T)) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 0 < s * √(2 * π) := by positivity
  have inj : Function.Injective fun j : ℕ => (T : ℤ) + j := fun a b h => by simpa using h
  rw [mean, ← inj.tsum_eq (f := fun x => gauss s 0 x * ind ((T : ℤ) ≤ x)) fun x hx => ⟨(x - T).toNat, by
    have : (T : ℤ) ≤ x := by by_contra c; exact hx (by simp [ind_neg c])
    simp only; omega⟩]
  set r := exp (-(T / s ^ 2)) with hr
  have r0 : 0 < r := exp_pos _
  have r1 : r * (1 + T / s ^ 2) ≤ 1 := by
    rw [hr, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm]; exact add_one_le_exp _
  have q : 0 < T / s ^ 2 := by positivity
  have r2 : r < 1 := by nlinarith
  calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (exp (-(T : ℝ) ^ 2 / (2 * s ^ 2)) / (s * √(2 * π)) * r ^ j) := ENNReal.tsum_le_tsum fun j => by
        refine (mul_le_of_le_one_right' (ind_le_one _)).trans ?_
        rw [gauss_apply hs.ne', div_mul_eq_mul_div, hr, ← exp_nat_mul, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (div_le_div₀ (exp_pos _).le (exp_le_exp.2 ?_) hc (le_theta_zero hs))
        have : -(T : ℝ) ^ 2 / (2 * s ^ 2) + j * -(T / s ^ 2) = (-(T + j) ^ 2 + j ^ 2) / (2 * s ^ 2) := by field_simp; ring
        rw [this]; push_cast; rw [sub_zero]; gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ((summable_geometric_of_lt_one r0.le r2).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one r0.le r2]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have e : s ^ 2 / T * (T / s ^ 2) = 1 := by field_simp
        have : 0 < s ^ 2 / T := by positivity
        nlinarith [mul_le_mul_of_nonneg_left r1 this.le]
/-- Both tails. -/
theorem tail_both {s : ℝ} (hs : 0 < s) {T : ℕ} (hT : 0 < T) :
    mean (gauss s) (fun x => ind ((T : ℤ) ≤ |x|)) ≤ .ofReal (2 * (exp (-(T : ℝ) ^ 2 / (2 * s ^ 2)) / (s * √(2 * π)) * (1 + s ^ 2 / T))) := by
  have h := tail_one hs hT
  have h' := h
  rw [← neg_zero, ← gauss_map_neg hs.ne', mean_map] at h'
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_trans (mean_ind_mono _ fun x _ hx => le_abs.1 hx) ((mean_ind_or_le _ _ _).trans (add_le_add h h'))

/-- The words below the last running sum fall into cells, and cell `k` holds `f k` words. -/
theorem cells (f : ℕ → ℕ) (n : ℕ) (g : ℕ → ℝ≥0∞) : ∀ m ≤ n + 1,
    ∑ h ∈ range (∑ y ∈ range m, f y), g #{x ∈ range n | ∑ y ∈ range (x + 1), f y ≤ h} = ∑ k ∈ range m, f k * g k
  | 0, _ => by simp
  | m + 1, hm => by
    rw [sum_range_succ f, sum_range_add, cells f n g m (by omega), sum_range_succ _ m]
    congr 1
    rw [sum_congr rfl (g := fun _ => g m), sum_const, card_range, nsmul_eq_mul]
    intro i hi
    have mono {a b : ℕ} (h : a ≤ b) : ∑ y ∈ range a, f y ≤ ∑ y ∈ range b, f y := sum_le_sum_of_subset (range_mono h)
    rw [show {x ∈ range n | ∑ y ∈ range (x + 1), f y ≤ ∑ y ∈ range m, f y + i} = range m from ?_, card_range]
    ext x
    simp only [mem_filter, mem_range] at hi ⊢
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨by omega, (mono h).trans le_self_add⟩⟩
    by_contra c
    have := mono (show m + 1 ≤ x + 1 by omega)
    rw [sum_range_succ] at this; omega
theorem sum_pairs (g : ℕ → ℝ≥0∞) : ∀ M, ∑ w ∈ range (2 * M), g w = ∑ h ∈ range M, (g (2 * h) + g (2 * h + 1))
  | 0 => by simp
  | M + 1 => by rw [mul_add, mul_one, sum_range_succ, sum_range_succ, sum_pairs g M, sum_range_succ, add_assoc]
/-- A mean over the words whose upper part lies below `S`. -/
theorem mean_words {N S : ℕ} [NeZero N] (h : 2 * S ≤ N) (g : ℕ → ℝ≥0∞) :
    mean (Common.unif (Fin N)) (fun w => if w.val / 2 < S then g w.val else 0) = (∑ h ∈ range S, (g (2 * h) + g (2 * h + 1))) / N := by
  rw [mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun w => if w / 2 < S then g w else 0), ← sum_filter, ← sum_pairs]
  congr 2
  ext w; simp only [mem_filter, mem_range]; omega

/-- The number of words in a cell. -/
def cell (y : ℕ) : ℕ := ⌊(if y = 0 then 2 ^ 31 else 2 ^ 32) * (gauss 32 0 y).toReal⌋₊
theorem gauss_even (x : ℤ) : gauss 32 0 (-x) = gauss 32 0 x := by simpa using gauss_neg (s := 32) (by norm_num) 0 x
theorem mass_near : ∀ n : ℕ, mean (gauss 32) (fun x => ind (|x| ≤ n)) = ∑ y ∈ range (n + 1), (if y = 0 then 1 else 2) * gauss 32 0 y
  | 0 => by simp [mean_ind_eq]
  | n + 1 => by
    rw [sum_range_succ, ← mass_near n, if_neg n.succ_ne_zero, two_mul]
    nth_rw 2 [← gauss_even]
    rw [← mean_ind_eq, ← mean_ind_eq, ← mean_add, ← mean_add]
    refine mean_congr _ fun x _ => ?_
    simp only [ind, abs_le]; push_cast
    split_ifs <;> first | omega | simp
theorem mass_near_real : ∑ y ∈ range (190 + 1), (if y = 0 then 2 ^ 31 else 2 ^ 32) * (gauss 32 0 y).toReal =
    2 ^ 31 * (mean (gauss 32) fun x => ind (|x| ≤ (190 : ℕ))).toReal := by
  rw [mass_near, ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (by split <;> simp) (PMF.apply_ne_top _ _), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul]; split <;> norm_num <;> ring
theorem sizes_le : (sizes 190 : ℝ) ≤ 2 ^ 31 := by
  rw [sizes, Nat.cast_sum]
  refine (sum_le_sum fun y _ => Nat.floor_le (by positivity)).trans (mass_near_real.trans_le ?_)
  exact mul_le_of_le_one_right (by positivity) (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one _ _))
theorem sqrt_ge : 2.5 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
theorem sizes_ge : (2 : ℝ) ^ 31 - 200 ≤ sizes 190 := by
  have t := tail_both (s := 32) (T := 191) (by norm_num) (by norm_num)
  have a := mean_ind_add_not (gauss 32) fun x => |x| ≤ (190 : ℕ)
  have e : exp (-((191 : ℕ) : ℝ) ^ 2 / (2 * 32 ^ 2)) ≤ 2⁻¹ ^ 25 * (2 / 3) := by
    have : exp (-((191 : ℕ) : ℝ) ^ 2 / (2 * 32 ^ 2)) ≤ exp (25 * -log 2) * exp (-0.48) := by
      rw [← exp_add]; exact exp_le_exp.2 (by push_cast; linarith [log_two_lt_d9])
    rw [show (25 : ℝ) = (25 : ℕ) by norm_num, exp_nat_mul, exp_neg, exp_log two_pos, exp_neg] at this
    refine this.trans (mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ (by norm_num) ?_) (by positivity))
    linarith [quadratic_le_exp_of_nonneg (x := 0.48) (by norm_num)]
  have b : mean (gauss 32) (fun x => ind ¬ |x| ≤ (190 : ℕ)) ≤ .ofReal (9 / 2 ^ 31) := by
    refine le_trans (mean_ind_mono _ fun x _ hx => by push_cast at hx ⊢; omega) (t.trans (ENNReal.ofReal_le_ofReal ?_))
    calc _ ≤ 2 * (2⁻¹ ^ 25 * (2 / 3) / (32 * 2.5) * (1 + 32 ^ 2 / ((191 : ℕ) : ℝ))) := by gcongr; exact sqrt_ge
      _ ≤ _ := by norm_num
  have c := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) (a.ge.trans (add_le_add_right b _))
  have d : ∑ y ∈ range (190 + 1), (if y = 0 then 2 ^ 31 else 2 ^ 32) * (gauss 32 0 y).toReal ≤ ∑ y ∈ range (190 + 1), ((cell y : ℝ) + 1) :=
    sum_le_sum fun y _ => (Nat.lt_floor_add_one _).le
  rw [mass_near_real, sum_add_distrib, ← Nat.cast_sum, sum_const, card_range] at d
  change _ ≤ (sizes 190 : ℝ) + _ at d
  generalize (sizes 190 : ℝ) = S at d ⊢
  generalize (mean (gauss 32) fun x => ind (|x| ≤ (190 : ℕ))).toReal = m at c d
  norm_num at c d ⊢; linarith

/-- A mean over a table as a sum over its cells. -/
theorem mean_cells {N n : ℕ} [NeZero N] (f sz : ℕ → ℕ) (hf : ∀ x, sz x = ∑ y ∈ range (x + 1), f y) (h : 2 * sz n ≤ N) (g : ℤ → ℝ≥0∞) :
    2 * sz n * mean ((given (Common.unif (Fin N)) fun w => w.val / 2 < sz n).map fun w =>
      let s : ℤ := #{x ∈ range n | sz x ≤ w.val / 2}; if w.val % 2 = 1 then -s else s) g = ∑ k ∈ range (n + 1), f k * (g k + g (-k)) := by
  have e := mul_mean_given (Common.unif (Fin N)) (fun w => w.val / 2 < sz n) fun w =>
    g (let s : ℤ := #{x ∈ range n | sz x ≤ w.val / 2}; if w.val % 2 = 1 then -s else s)
  have e1 := mean_words h fun _ => 1
  have e2 := mean_words h fun w => g (let s : ℤ := #{x ∈ range n | sz x ≤ w / 2}; if w % 2 = 1 then -s else s)
  have e3 := cells f n (fun k => g k + g (-k)) (n + 1) le_rfl
  have N0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e4 : mean (Common.unif (Fin N)) (fun w => ind (w.val / 2 < sz n)) = 2 * sz n / N := by
    refine Eq.trans (mean_congr _ fun w _ => by simp [ind]) (e1.trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul, one_add_one_eq_two, mul_comm]
  rw [← mean_ind, e4] at e
  have e5 := (e.trans (mean_congr _ fun w _ => by congr)).trans e2
  simp only [← hf] at e3
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ENNReal.mul_left_inj (by simp) (by simpa using N0)] at e5
  rw [mean_map, ← e3, e5]
  refine sum_congr rfl fun w _ => ?_
  simp [show (2 * w + 1) / 2 = w by omega]
theorem table_apply (x : ℤ) : 2 * sizes 190 * (tableEntry x).toReal = if |x| ≤ 190 then (if x = 0 then 2 else 1) * (cell x.natAbs : ℝ) else 0 := by
  have h : 2 * sizes 190 ≤ 2 ^ 32 := by
    have := sizes_le; generalize sizes 190 = S at this ⊢; norm_cast at this; omega
  have e := mean_cells cell sizes (fun _ => rfl) h fun y => ind (y = x)
  rw [mean_ind_eq, sum_congr rfl (g := fun k => if k = x.natAbs then (if x = 0 then 2 else 1) * (cell k : ℝ≥0∞) else 0) fun k _ => by
    unfold ind; split_ifs <;> first | omega | simp [mul_comm, one_add_one_eq_two], sum_ite_eq'] at e
  have e := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at e
  refine e.trans ?_
  simp only [mem_range, abs_le]
  split_ifs <;> first | omega | simp
theorem cell_bounds (x : ℤ) : (if x = 0 then 2 else 1) * (cell x.natAbs : ℝ) ≤ 2 ^ 32 * (gauss 32 0 x).toReal ∧
    2 ^ 32 * (gauss 32 0 x).toReal ≤ (if x = 0 then 2 else 1) * (cell x.natAbs : ℝ) + 2 := by
  have e : gauss 32 0 x.natAbs = gauss 32 0 x := by rcases abs_choice x with h | h <;> simp [h, gauss_even]
  have a : (cell x.natAbs : ℝ) ≤ _ := Nat.floor_le (by positivity)
  have b : _ < (cell x.natAbs : ℝ) + 1 := Nat.lt_floor_add_one _
  simp only [e, Int.natAbs_eq_zero] at a b
  split_ifs at a b ⊢ <;> constructor <;> linarith

theorem table_le : RatioLe (.ofReal (1 + 2⁻¹ ^ 23)) tableEntry (gauss 32) := fun x => by
  rw [← ENNReal.ofReal_toReal (tableEntry.apply_ne_top x), ← ENNReal.ofReal_toReal ((gauss 32).apply_ne_top x), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a := table_apply x
  have b := (cell_bounds x).1
  have c := sizes_ge
  have d : 0 ≤ (gauss 32 0 x).toReal := ENNReal.toReal_nonneg
  have e : 0 ≤ (tableEntry x).toReal := ENNReal.toReal_nonneg
  generalize (sizes 190 : ℝ) = S at a c
  have : 2 * S * (tableEntry x).toReal ≤ 2 ^ 32 * (gauss 32 0 x).toReal := by rw [a]; split; exacts [b, by positivity]
  nlinarith [mul_le_mul_of_nonneg_right c e]
theorem table_ge (x : ℤ) (h : |x| ≤ 190) : gauss 32 0 x ≤ tableEntry x + 2⁻¹ ^ 31 := by
  rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (by simp [PMF.apply_ne_top]), ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp)]
  have a := table_apply x
  have b := (cell_bounds x).2
  have c := sizes_le
  have e : 0 ≤ (tableEntry x).toReal := ENNReal.toReal_nonneg
  generalize (sizes 190 : ℝ) = S at a c
  rw [if_pos h] at a
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right c e]
theorem matrix_le : RatioLe (.ofReal (exp 0.0022)) testMatrix (each 70 fun _ => each 257 fun _ => gauss 32) := by
  refine (ratioLe_each_pow 70 fun _ => ratioLe_each_pow 257 fun _ => table_le).mono ?_
  rw [← pow_mul, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (add_one_le_exp (2⁻¹ ^ 23))) _).trans ?_)
  rw [← exp_nat_mul]; exact exp_le_exp.2 (by norm_num)

end Glaze.Game.Joined.Trials
