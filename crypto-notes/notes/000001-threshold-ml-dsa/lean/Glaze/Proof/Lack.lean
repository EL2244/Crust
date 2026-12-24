import Glaze.Statement.Attempt
import Glaze.Proof.CombLaw

/-! # Glaze, lemma 5 (a): the mass that the true exponential lacks -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory ProbabilityTheory Real Set Classical
open scoped ENNReal

variable {N : ℕ} (table : Fin N → ℝ)

/-- The mass of an atom. -/
def wt (N : ℕ) (K : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(K + 1)) / N)

instance (I : Set ℤ) : SFinite (tablePart N table I) := by unfold tablePart; infer_instance
instance : SFinite (tableLaw N table) := by unfold tableLaw; infer_instance

lemma lintegral_tableLaw {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂tableLaw N table = ∑' K : ℤ, ∑' J, wt N K * g (K * log 2 + table J) := by
  rw [tableLaw, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]
  exact ENNReal.tsum_prod (f := fun (K : ℤ) (J : Fin N) => wt N K * g (K * log 2 + table J))

lemma lintegral_tablePart (I : Set ℤ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂tablePart N table I = ∑' K : ℤ, if K ∈ I then ∑' J, wt N K * g (K * log 2 + table J) else 0 := by
  rw [tablePart, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]
  refine (ENNReal.tsum_prod (f := fun (K : I) (J : Fin N) => wt N K.1 * g (K.1 * log 2 + table J))).trans ?_
  rw [tsum_subtype I fun K : ℤ => ∑' J, wt N K * g (K * log 2 + table J)]
  exact tsum_congr fun K => by rw [indicator_apply]

/-- The table's measure splits into the terms below 0, from 0 to `n - 1`, and from `n` on. -/
lemma tableLaw_split (n : ℕ) : tableLaw N table =
    tablePart N table (Iio 0) + tablePart N table (Ico 0 n) + tablePart N table (Ici n) := by
  ext A hA
  have hg : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, lintegral_add_measure, lintegral_add_measure,
    lintegral_tableLaw table hg, lintegral_tablePart table _ hg, lintegral_tablePart table _ hg,
    lintegral_tablePart table _ hg, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun K => ?_
  simp only [mem_Iio, mem_Ico, mem_Ici]
  rcases lt_or_ge K 0 with h | h
  · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; simp
  · rcases lt_or_ge K n with h' | h'
    · rw [if_neg (by omega), if_pos ⟨h, h'⟩, if_neg (by omega)]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_pos h']; simp

lemma tsum_wt (hN : 0 < N) (K : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    ∑' _ : Fin N, wt N K * ENNReal.ofReal c = ENNReal.ofReal ((2 : ℝ) ^ (-(K + 1)) * c) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, wt,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

lemma part_univ (hN : 0 < N) (I : Set ℤ) :
    tablePart N table I univ = ∑' K : ℤ, if K ∈ I then ENNReal.ofReal ((2 : ℝ) ^ (-(K + 1))) else 0 := by
  rw [← lintegral_one, lintegral_tablePart table I (g := fun _ => 1) measurable_const]
  refine tsum_congr fun K => ?_
  have := tsum_wt hN K zero_le_one
  rw [ENNReal.ofReal_one, mul_one ((2 : ℝ) ^ _)] at this
  rw [this]

lemma mid_univ (hN : 0 < N) (n : ℕ) : tablePart N table (Ico 0 n) univ = ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ n) := by
  rw [part_univ table hN]
  refine (tsum_eq_sum (s := (Finset.range n).map Nat.castEmbedding) fun K hK => if_neg fun h => hK (by
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    exact ⟨K.toNat, by have := h.1; have := h.2; omega, by have := h.1; omega⟩)).trans ?_
  rw [Finset.sum_map]
  refine (Finset.sum_congr (g := fun j => ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1))) rfl fun j hj => ?_).trans ?_
  · have := Finset.mem_range.1 hj
    rw [Nat.castEmbedding_apply, if_pos ⟨by omega, by omega⟩, inv_pow, ← zpow_natCast, ← zpow_neg]
    push_cast; rfl
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma ofReal_geometric {c : ℝ} (hc : 0 ≤ c) : ∑' j : ℕ, ENNReal.ofReal (c / 2 / 2 ^ j) = ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hasSum_geometric_two' c).summable, tsum_geometric_two']

lemma high_univ (hN : 0 < N) (n : ℕ) : tablePart N table (Ici n) univ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
  have inj : Function.Injective fun j : ℕ => (n : ℤ) + j := fun a b h => by simpa using h
  rw [part_univ table hN, ← inj.tsum_eq (fun K hK => by
    have : K ∈ Ici (n : ℤ) := by by_contra h; exact hK (if_neg h)
    exact ⟨(K - n).toNat, by have := mem_Ici.1 this; simp only; omega⟩), ← ofReal_geometric (by positivity)]
  refine tsum_congr fun j => ?_
  rw [if_pos (by simp)]
  congr 1
  rw [show -((n : ℤ) + j + 1) = -((n + j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  field_simp
  rw [one_div, inv_pow, pow_succ, pow_add]
  field_simp

variable {table}

/-- The atoms below zero are those with `K < 0`. -/
lemma atom_neg_iff (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (K : ℤ) (J : Fin N) : K * log 2 + table J < 0 ↔ K < 0 := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  constructor
  · intro h
    by_contra hK
    have : (0 : ℝ) ≤ K := by exact_mod_cast not_lt.1 hK
    nlinarith [(ht J).1, mul_nonneg this h2.le]
  · intro h
    have : (K : ℝ) ≤ -1 := by exact_mod_cast (by omega : K ≤ -1)
    nlinarith [(ht J).2]

lemma low_Ici (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (y : ℝ) :
    tablePart N table (Iio 0) (Ici y) = tableLaw N table (Ico y 0) := by
  rw [← lintegral_indicator_one measurableSet_Ici, ← lintegral_indicator_one measurableSet_Ico,
    lintegral_tableLaw table (measurable_one.indicator measurableSet_Ico),
    lintegral_tablePart table _ (measurable_one.indicator measurableSet_Ici)]
  refine tsum_congr fun K => ?_
  split_ifs with h
  · refine tsum_congr fun J => ?_
    have := (atom_neg_iff ht K J).2 h
    simp only [indicator_apply, mem_Ici, mem_Ico, this, and_true]
  · refine (ENNReal.tsum_eq_zero.2 fun J => ?_).symm
    have : ¬ K * log 2 + table J < 0 := fun e => h ((atom_neg_iff ht K J).1 e)
    simp [indicator_apply, this]

/-- `L(x) ≤ 2 e^{2x}`. -/
lemma low_le (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (x : ℝ) :
    tableLaw N table (Ico (-x) 0) ≤ ENNReal.ofReal (2 * exp (2 * x)) := by
  have inj : Function.Injective fun j : ℕ => -1 - (j : ℤ) := fun a b h => by simpa using h
  rw [← low_Ici ht, ← lintegral_indicator_one measurableSet_Ici,
    lintegral_tablePart table _ (measurable_one.indicator measurableSet_Ici), ← inj.tsum_eq (fun K hK => by
      have : K ∈ Iio (0 : ℤ) := by by_contra h; exact hK (if_neg h)
      exact ⟨(-1 - K).toNat, by have := mem_Iio.1 this; simp only; omega⟩), ← ofReal_geometric (by positivity)]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [if_pos (by simp only [mem_Iio]; omega)]
  have hb : ∀ J, (Ici (-x)).indicator (1 : ℝ → ℝ≥0∞) (((-1 - (j : ℤ) : ℤ) : ℝ) * log 2 + table J) ≤
      ENNReal.ofReal (exp (2 * x) / 4 ^ j) := by
    intro J
    rw [indicator_apply]
    split_ifs with h
    · refine ENNReal.one_le_ofReal.2 ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      have h1 : (j : ℝ) * log 2 ≤ x := by
        have := mem_Ici.1 h
        push_cast at this
        nlinarith [(ht J).2]
      calc (4 : ℝ) ^ j = exp (2 * (j * log 2)) := by
            rw [show 2 * (j * log 2) = (2 * j : ℕ) * log 2 by push_cast; ring, exp_nat_mul, exp_log two_pos, pow_mul]
            norm_num
        _ ≤ exp (2 * x) := exp_le_exp.2 (by linarith)
    · exact zero_le
  refine (ENNReal.tsum_le_tsum fun J => mul_le_mul_right (hb J) _).trans (le_of_eq ?_)
  rw [tsum_wt hN _ (by positivity)]
  congr 1
  rw [show -(-1 - (j : ℤ) + 1) = (j : ℤ) by ring, zpow_natCast, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  field_simp

lemma low_ne_top (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (x : ℝ) : tableLaw N table (Ico (-x) 0) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (low_le hN ht x)

lemma lowMass_nonneg (x : ℝ) : 0 ≤ lowMass N table x := ENNReal.toReal_nonneg

lemma lowMass_mono (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) : Monotone (lowMass N table) := fun x y h =>
  ENNReal.toReal_mono (low_ne_top hN ht y) (measure_mono (Ico_subset_Ico_left (neg_le_neg h)))

lemma integrable_exp_dither (s c t : ℝ) : Integrable (fun x => exp (t * (x + c))) (dither s) := by
  have := (integrable_exp_mul_gaussianReal (μ := -s ^ 2 / 2) (v := (s ^ 2).toNNReal) t).const_mul (exp (t * c))
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [← exp_add]; congr 1; ring

lemma integrable_lowMass (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (s Λ a : ℝ) :
    Integrable (fun x => lowMass N table (a + x - Λ)) (dither s) := by
  refine ((integrable_exp_dither s (a - Λ) 2).const_mul 2).mono'
    ((lowMass_mono hN ht).measurable.comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (lowMass_nonneg _), show x + (a - Λ) = a + x - Λ by ring]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (low_le hN ht _)

lemma lackLow_nonneg (s Λ a : ℝ) : 0 ≤ lackLow N table s Λ a := integral_nonneg fun _ => lowMass_nonneg _

lemma lackLow_mono (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (s Λ : ℝ) : Monotone (lackLow N table s Λ) :=
  fun a b h => integral_mono (integrable_lowMass hN ht s Λ a) (integrable_lowMass hN ht s Λ b) fun x =>
    lowMass_mono hN ht (by linarith)

lemma lackHigh_nonneg (n : ℕ) (s Λ W lam a : ℝ) : 0 ≤ lackHigh n s Λ W lam a :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)

/-- The mass of the terms `K < 0` from `Λ - a` on is `δ(a)`. -/
lemma low_mass (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (s Λ a : ℝ) :
    Measure.conv (tablePart N table (Iio 0)) (dither s) (Ici (Λ - a)) = ENNReal.ofReal (lackLow N table s Λ a) := by
  rw [Measure.conv_comm, ← lintegral_indicator_one measurableSet_Ici,
    Measure.lintegral_conv (measurable_one.indicator measurableSet_Ici), lackLow,
    ofReal_integral_eq_lintegral_ofReal (integrable_lowMass hN ht s Λ a)
      (Filter.Eventually.of_forall fun _ => lowMass_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [lowMass, ENNReal.ofReal_toReal (low_ne_top hN ht _), ← low_Ici ht, ← lintegral_indicator_one measurableSet_Ici]
  refine lintegral_congr fun e => ?_
  simp only [indicator_apply, mem_Ici, Pi.one_apply]
  exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl

/-- The mass of the terms `K ≥ n` below `Λ + W - a` is at most `δ'(a)`. -/
lemma high_mass (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (n : ℕ) (s Λ W a : ℝ) {lam : ℝ} (hl : 0 < lam) :
    Measure.conv (tablePart N table (Ici n)) (dither s) (Iio (Λ + W - a)) ≤ ENNReal.ofReal (lackHigh n s Λ W lam a) := by
  have hi : Integrable (fun x => exp (-lam * (a + x - Λ - W + n * log 2))) (dither s) :=
    (integrable_exp_dither s (a - Λ - W + n * log 2) (-lam)).congr (Filter.Eventually.of_forall fun x => by
      simp only; congr 2; ring)
  have hA : Measurable ((Iio (Λ + W - a)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iio
  rw [Measure.conv_comm, ← lintegral_indicator_one measurableSet_Iio, Measure.lintegral_conv hA, lackHigh,
    ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← high_univ table hN n, mul_comm, ← lintegral_const,
    lintegral_tablePart table _ (g := fun e => (Iio (Λ + W - a)).indicator 1 (x + e)) (hA.comp (by fun_prop)),
    lintegral_tablePart table _ measurable_const]
  refine ENNReal.tsum_le_tsum fun K => ?_
  split_ifs with h
  · refine ENNReal.tsum_le_tsum fun J => mul_le_mul_right ?_ _
    rw [indicator_apply]
    split_ifs with h'
    · refine ENNReal.one_le_ofReal.2 (one_le_exp ?_)
      have h1 : (n : ℝ) ≤ K := by exact_mod_cast mem_Ici.1 h
      have h2 := mul_le_mul_of_nonneg_right h1 (log_pos one_lt_two).le
      have h3 := mem_Iio.1 h'
      have : a + x - Λ - W + n * log 2 ≤ 0 := by linarith [(ht J).1]
      nlinarith
    · exact zero_le
  · exact le_rfl

theorem lack : Lack := by
  intro N n table s Λ W lam top bottom hN ht hl
  refine ⟨mid_univ table hN n, ?_, ?_⟩
  · rw [tableLaw_split table n, Measure.add_conv, Measure.add_conv, Measure.restrict_add, Measure.restrict_add,
      Glaze.lack, add_comm (Measure.restrict _ _) (Measure.restrict _ _), add_assoc]
    exact add_le_add Measure.restrict_le_self (add_le_add (Measure.restrict_mono Ico_subset_Ici_self le_rfl)
      (Measure.restrict_mono Ico_subset_Iio_self le_rfl))
  · rw [Glaze.lack, Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ, low_mass hN ht,
      ENNReal.ofReal_add (lackLow_nonneg _ _ _) (lackHigh_nonneg _ _ _ _ _ _)]
    exact add_le_add le_rfl (high_mass hN ht n s Λ W bottom hl)

end Glaze.Proof
