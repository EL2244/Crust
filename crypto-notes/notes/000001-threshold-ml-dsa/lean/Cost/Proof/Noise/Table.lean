import Common.Tools.StatDistBind
import Cost.Statement.Ladder
/-! # A sampler by a table of thresholds, and its distance from the distribution that it stands for -/
noncomputable section
namespace Cost.Ladder
open Classical Common Finset
open scoped ENNReal
variable (ν : PMF ℤ) (B k : ℕ)

/-- The mass at place j of [-B, B), in units of 2^-k, rounded down. -/
def grain (j : ℕ) : ℕ := ⌊(ν ((j : ℤ) - B)).toReal * 2 ^ k⌋₊
def level (j : ℕ) : ℕ := ∑ i ∈ range j, grain ν B k i
def thresholds : List ℕ := (List.range (2 * B)).map fun j => level ν B k (j + 1)
/-- The value read from the number u: the count of thresholds up to u, less B. -/
def lookUp (l : List ℕ) (B u : ℕ) : ℤ := (l.countP fun y => decide (y ≤ u) : ℕ) - (B : ℤ)
def bitsLaw (k : ℕ) : PMF ℕ := (unif (Fin (2 ^ k))).map Fin.val
def tabled : PMF ℤ := (bitsLaw k).map (lookUp (thresholds ν B k) B)

theorem level_mono : Monotone (level ν B k) := fun _ _ h => sum_le_sum_of_subset (range_subset_range.2 h)
theorem grain_le (j : ℕ) : (grain ν B k j : ℝ≥0∞) ≤ ν ((j : ℤ) - B) * 2 ^ k := by
  have h : (grain ν B k j : ℝ) ≤ (ν ((j : ℤ) - B)).toReal * 2 ^ k := Nat.floor_le (by positivity)
  have := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ν.apply_ne_top _),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at this
theorem le_grain (j : ℕ) : ν ((j : ℤ) - B) * 2 ^ k ≤ grain ν B k j + 1 := by
  have h : (ν ((j : ℤ) - B)).toReal * 2 ^ k ≤ (grain ν B k j + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  have := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ν.apply_ne_top _),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_add, Nat.cast_one] at this
theorem sum_places (n : ℕ) : ∑ j ∈ range n, ν ((j : ℤ) - B) ≤ 1 := by
  rw [← sum_image (s := range n) (g := fun j : ℕ => (j : ℤ) - B) (f := ν) fun _ _ _ _ e => by simpa using e]
  exact (ENNReal.sum_le_tsum _).trans ν.tsum_coe.le
/-- The grains, and the mass of the next place, fit into 2^k. -/
theorem level_add (n : ℕ) : (level ν B k n : ℝ≥0∞) + ν ((n : ℤ) - B) * 2 ^ k ≤ 2 ^ k := by
  calc _ ≤ (∑ j ∈ range (n + 1), ν ((j : ℤ) - B)) * 2 ^ k := by
        rw [sum_range_succ, add_mul, sum_mul, level, Nat.cast_sum]
        exact add_le_add_left (sum_le_sum fun j _ => grain_le ν B k j) _
    _ ≤ _ := mul_le_of_le_one_left' (sum_places ν B _)
theorem level_le (n : ℕ) : level ν B k n ≤ 2 ^ k := by exact_mod_cast le_self_add.trans (level_add ν B k n)
theorem count_at {j u : ℕ} (hj : j ≤ 2 * B) (lo : level ν B k j ≤ u) (hi : j < 2 * B → u < level ν B k (j + 1)) :
    lookUp (thresholds ν B k) B u = j - B := by
  have : (thresholds ν B k).countP (fun y => decide (y ≤ u)) = (List.range (2 * B)).countP (fun i => decide (i < j)) := by
    rw [thresholds, List.countP_map]
    refine List.countP_congr fun i hi' => ?_
    have := List.mem_range.1 hi'
    simp only [Function.comp, decide_eq_true_eq]
    exact ⟨fun h => by_contra fun e => absurd ((level_mono ν B k (show j + 1 ≤ i + 1 by omega)).trans h) (not_le.2 (hi (by omega))),
      fun h => (level_mono ν B k (show i + 1 ≤ j by omega)).trans lo⟩
  have e : ∀ n, (List.range n).countP (fun i => decide (i < j)) = min n j := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.countP_append, ih]; by_cases h : n < j <;> simp [h] <;> omega
  rw [lookUp, this, e, min_eq_right hj]
/-- An interval of numbers on which f has one value gives that value its mass. -/
theorem mass_ge {f : ℕ → ℤ} {x : ℤ} {lo hi : ℕ} (h : hi ≤ 2 ^ k) (hf : ∀ u, lo ≤ u → u < hi → f u = x) :
    ((hi - lo : ℕ) : ℝ≥0∞) ≤ (bitsLaw k).map f x * 2 ^ k := by
  have top : (2 : ℝ≥0∞) ^ k ≠ ⊤ := by simp
  have one (u : ℕ) (hu : u < 2 ^ k) : bitsLaw k u * 2 ^ k = 1 := by
    rw [bitsLaw, PMF.map_apply, tsum_eq_single (⟨u, hu⟩ : Fin (2 ^ k)) fun v hv => by
        rw [if_neg fun e : u = v.val => hv (Fin.ext e.symm)], if_pos rfl,
      PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_mul_cancel (by simp) top]
  rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Ico lo hi))
  rw [sum_congr rfl fun u hu => (show _ = (1 : ℝ≥0∞) by
    rw [if_pos (hf u (mem_Ico.1 hu).1 (mem_Ico.1 hu).2).symm, one u ((mem_Ico.1 hu).2.trans_le h)])]
  simp
theorem near_inside {j : ℕ} (hj : j < 2 * B) : ν ((j : ℤ) - B) - tabled ν B k ((j : ℤ) - B) ≤ (2 ^ k)⁻¹ := by
  have top : (2 : ℝ≥0∞) ^ k ≠ ⊤ := by simp
  have h := mass_ge k (level_le ν B k (j + 1)) fun u lo hi => count_at ν B k hj.le lo fun _ => hi
  rw [level, sum_range_succ, ← level, Nat.add_sub_cancel_left] at h
  rw [tsub_le_iff_left, ← ENNReal.mul_le_mul_iff_left (c := 2 ^ k) (by simp) top, add_mul, ENNReal.inv_mul_cancel (by simp) top]
  exact (le_grain ν B k j).trans (add_le_add_left h _)
theorem near_top : ν B ≤ tabled ν B k B := by
  have top : (2 : ℝ≥0∞) ^ k ≠ ⊤ := by simp
  have h := mass_ge k (lo := level ν B k (2 * B)) le_rfl fun u lo _ => count_at ν B k le_rfl lo fun e => absurd e (lt_irrefl _)
  have g := level_add ν B k (2 * B)
  rw [show ((2 * B : ℕ) : ℤ) - B = B by push_cast; ring] at h g
  rw [← ENNReal.mul_le_mul_iff_left (c := 2 ^ k) (by simp) top]
  refine le_trans ?_ h
  rw [ENNReal.natCast_sub, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.le_sub_of_add_le_left (by simp) g
/-- The sampler loses the tails, and one unit at each place but the last. -/
theorem statDist_tabled : statDist ν (tabled ν B k) ≤ tail ν B + 2 * B / 2 ^ k := by
  have key : excess ν (tabled ν B k) ≤ ν.toOuterMeasure {x | B < x.natAbs} + (2 * B : ℕ) * (2 ^ k)⁻¹ := by
    let S := (range (2 * B)).image fun j : ℕ => (j : ℤ) - B
    have card : #S ≤ 2 * B := card_image_le.trans (card_range _).le
    calc _ ≤ ∑' x, ({x : ℤ | B < x.natAbs}.indicator ν x + if x ∈ S then (2 ^ k)⁻¹ else 0) := ENNReal.tsum_le_tsum fun x => by
          by_cases h : B < x.natAbs
          · rw [Set.indicator_of_mem (show x ∈ {x : ℤ | B < x.natAbs} from h)]; exact tsub_le_self.trans le_self_add
          · by_cases e : x = B
            · rw [e, tsub_eq_zero_of_le (near_top ν B k)]; exact zero_le
            · have hj : (x + B).toNat < 2 * B := by omega
              have ex : (((x + B).toNat : ℕ) : ℤ) - B = x := by omega
              rw [if_pos (mem_image.2 ⟨_, mem_range.2 hj, ex⟩)]
              exact (ex ▸ near_inside ν B k hj).trans le_add_self
      _ ≤ _ := by
          rw [ENNReal.tsum_add, PMF.toOuterMeasure_apply, tsum_eq_sum (s := S) fun x hx => if_neg hx,
            sum_congr rfl fun x hx => if_pos hx, sum_const, nsmul_eq_mul]
          gcongr
  refine (statDist_le_toReal (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)⟩) key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (event_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)), tail]
  simp [div_eq_mul_inv]
end Cost.Ladder
