import RobustTables.Statement.Counts
import Common.Tools.Mean

/-! # A uniform audited set misses few given attempts

The chance that a uniform set of `a` among `b` misses `m` given ones is a ratio of two binomial coefficients. Each further given member multiplies it by at
most `1 - a/b`. -/
noncomputable section
namespace RobustTables
open Common Finset Function Classical
open scoped ENNReal
namespace Luck

theorem choose_step {n k a : ℕ} (h : k + 1 ≤ n) : k.choose a * n ≤ (k + 1).choose a * (n - a) := by
  have e := Nat.choose_mul_succ_eq k a
  have b : (k + 1 - a) * n ≤ (n - a) * (k + 1) := by
    rw [Nat.sub_mul, Nat.sub_mul, mul_comm n]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _
  refine Nat.le_of_mul_le_mul_right ?_ k.succ_pos
  calc k.choose a * n * (k + 1) = k.choose a * (k + 1) * n := by ring
    _ = (k + 1).choose a * ((k + 1 - a) * n) := by rw [e, mul_assoc]
    _ ≤ (k + 1).choose a * ((n - a) * (k + 1)) := Nat.mul_le_mul_left _ b
    _ = _ := by rw [mul_assoc]
theorem choose_pow (n a : ℕ) : ∀ m ≤ n, (n - m).choose a * n ^ m ≤ n.choose a * (n - a) ^ m
  | 0, _ => by simp
  | m + 1, h => by
    have s := choose_step (n := n) (k := n - (m + 1)) (a := a) (by omega)
    rw [show n - (m + 1) + 1 = n - m by omega] at s
    calc (n - (m + 1)).choose a * n ^ (m + 1) = (n - (m + 1)).choose a * n * n ^ m := by ring
      _ ≤ (n - m).choose a * (n - a) * n ^ m := Nat.mul_le_mul_right _ s
      _ = (n - m).choose a * n ^ m * (n - a) := by ring
      _ ≤ n.choose a * (n - a) ^ m * (n - a) := Nat.mul_le_mul_right _ (choose_pow n a m (by omega))
      _ = _ := by ring

variable {A U K : Finset ℕ} {a : ℕ}
theorem subsets_eq (h : a ≤ #A) : subsets A a = PMF.uniformOfFinset _ (powersetCard_nonempty.2 h) :=
  dif_pos (powersetCard_nonempty.2 h)
/-- An audited set lies in `A` and has the size that was asked for. -/
theorem mem_subsets_iff (h : a ≤ #A) : K ∈ (subsets A a).support ↔ K ⊆ A ∧ #K = a := by
  rw [subsets_eq h, PMF.mem_support_uniformOfFinset_iff, mem_powersetCard]
theorem mem_subsets (h : a ≤ #A) (hK : K ∈ (subsets A a).support) : K ⊆ A ∧ #K = a := (mem_subsets_iff h).1 hK
/-- An audited set lies in `A`, whatever size was asked for. -/
theorem subset_of_mem_subsets (hK : K ∈ (subsets A a).support) : K ⊆ A := by
  by_cases h : a ≤ #A
  · exact (mem_subsets h hK).1
  · rw [subsets, dif_neg (mt powersetCard_nonempty.1 h)] at hK
    obtain rfl : K = ∅ := (PMF.mem_support_pure_iff _ _).1 hK
    exact empty_subset _
/-- The chance of a miss as a ratio of binomial coefficients. -/
theorem miss_eq (hU : U ⊆ A) (h : a ≤ #A) :
    (subsets A a).toOuterMeasure {K | Disjoint K U} = ((#A - #U).choose a : ℝ≥0∞) / ((#A).choose a : ℝ≥0∞) := by
  rw [subsets_eq h, PMF.toOuterMeasure_uniformOfFinset_apply, card_powersetCard, ← card_sdiff_of_subset hU,
    ← card_powersetCard a (A \ U)]
  refine congrArg (fun s : Finset (Finset ℕ) => ((#s : ℕ) : ℝ≥0∞) / ((#A).choose a : ℝ≥0∞)) ?_
  ext K
  simp only [mem_filter, mem_powersetCard, Set.mem_ofPred_eq, subset_sdiff]
  tauto
theorem miss_le (hU : U ⊆ A) (h1 : 1 ≤ a) (h : a ≤ #A) :
    ((subsets A a).toOuterMeasure {K | Disjoint K U}).toReal ≤ (1 - a / #A : ℝ) ^ #U := by
  have hb : (0 : ℝ) < #A := by exact_mod_cast h1.trans h
  have hc : (0 : ℝ) < (#A).choose a := by exact_mod_cast Nat.choose_pos h
  have k : (((#A - #U).choose a : ℕ) : ℝ) * (#A : ℝ) ^ #U ≤ (#A).choose a * (#A - a : ℝ) ^ #U := by
    rw [← Nat.cast_sub h]; exact_mod_cast choose_pow (#A) a (#U) (card_le_card hU)
  rw [miss_eq hU h, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, one_sub_div hb.ne', div_pow,
    div_le_div_iff₀ hc (by positivity), mul_comm (_ ^ _)]
  exact k
theorem geom {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (m : ℕ) : m * x ^ m * (1 - x) ≤ x * (1 - x ^ m) := by
  have s : ∑ _i ∈ range m, x ^ m ≤ ∑ i ∈ range m, x * x ^ i :=
    sum_le_sum fun i hi => by rw [← pow_succ']; exact pow_le_pow_of_le_one h0 h1 (mem_range.1 hi)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at s
  rw [← mul_neg_geom_sum x m]
  nlinarith [mul_le_mul_of_nonneg_right s (sub_nonneg.2 h1)]
end Luck

theorem misses : Misses := fun A U a hU h1 h => by
  have k := Luck.miss_le hU h1 h
  refine ⟨k, ?_⟩
  have ha : (0 : ℝ) < a := by exact_mod_cast h1
  have hab : (a : ℝ) ≤ #A := by exact_mod_cast h
  have hb : (0 : ℝ) < #A := ha.trans_le hab
  have r0 : (0 : ℝ) < a / #A := by positivity
  have r1 : (a / #A : ℝ) ≤ 1 := (div_le_one hb).2 hab
  have g := Luck.geom (x := 1 - a / #A) (by linarith) (by linarith) (#U)
  have e : (#A - a : ℝ) / a = (1 - a / #A) / (a / #A) := by field_simp
  rw [e, div_mul_eq_mul_div, le_div_iff₀ r0]
  rw [sub_sub_cancel] at g
  have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (#U))) r0.le
  have a2 := mul_le_mul_of_nonneg_left (sub_le_sub_left k 1) (sub_nonneg.2 r1)
  exact a1.trans (g.trans a2)

namespace Luck
variable {A U : Finset ℕ} {a : ℕ} {ρ : ℝ}
/-- The form for potentials: the attempts that a miss lets through weigh at most `ρ` times the chance of a hit. -/
theorem misses_mean (hU : U ⊆ A) (h1 : 1 ≤ a) (h : a ≤ #A) (hρ : 0 ≤ ρ) (hr : (#A - a : ℝ) ≤ ρ * a) :
    (#U : ℝ≥0∞) * mean (subsets A a) (fun K => ind (Disjoint K U)) ≤
      ENNReal.ofReal ρ * mean (subsets A a) fun K => ind (¬ Disjoint K U) := by
  have k := (misses A U a hU h1 h).2
  have ha : (0 : ℝ) < a := by exact_mod_cast h1
  have s := mean_ind_add_not (subsets A a) fun K => Disjoint K U
  have t0 := mean_ind_ne_top (subsets A a) fun K => Disjoint K U
  have t1 := mean_ind_ne_top (subsets A a) fun K => ¬ Disjoint K U
  rw [← mean_ind] at k
  have s' := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add t0 t1, ENNReal.toReal_one] at s'
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by simp) t0) (ENNReal.mul_ne_top (by simp) t1), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hρ]
  refine k.trans ?_
  rw [← s', add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).2 hr) ENNReal.toReal_nonneg
theorem misses_mass (hU : U ⊆ A) (h1 : 1 ≤ a) (h : a ≤ #A) (hρ : 0 ≤ ρ) (hr : (#A - a : ℝ) ≤ ρ * a) :
    (#U : ℝ≥0∞) * (subsets A a).toOuterMeasure {K | Disjoint K U} ≤
      ENNReal.ofReal ρ * (subsets A a).toOuterMeasure {K | ¬ Disjoint K U} := by
  rw [← mean_ind, ← mean_ind]; exact misses_mean hU h1 h hρ hr
end Luck

end RobustTables
