import AllLive.Witness.SharpCells
import AllLive.Witness.SharpData
/-! # The mean of a power of a step function at `k/20 + ρ |ξ|`, by Abel's rule -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open scoped ENNReal

/-- The chance that `|ξ|` exceeds `m c`, from lower bounds on the masses of the cells below. -/
theorem tail_abs_le {c : ℝ} (hc : 0 < c) (m : ℕ) (μ : ℕ → ℝ) (hμ : ∀ i < m, μ i ≤ cellMass c i) :
    γ1.real {ξ | m * c < |ξ|} ≤ 1 - 2 * ∑ i ∈ range m, μ i := by
  have ms : MeasurableSet {ξ : ℝ | m * c < |ξ|} := measurableSet_lt measurable_const continuous_abs.measurable
  have a := cells_le (f := {ξ : ℝ | m * c < |ξ|}ᶜ.indicator 1) ((integrable_const 1).indicator ms.compl)
    (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hc (Ico (-(m : ℤ)) m) (fun _ => 1) fun k hk x hx => by
      obtain ⟨k1, k2⟩ := mem_Ico.1 hk
      have k1' : -(m : ℝ) ≤ k := by exact_mod_cast k1
      have k2' : (k : ℝ) + 1 ≤ m := by exact_mod_cast k2
      have : x ∈ {ξ : ℝ | m * c < |ξ|}ᶜ := fun h : m * c < |x| => h.not_ge (abs_le.2 ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩)
      exact Set.indicator_of_mem this _
  rw [integral_indicator_one ms.compl, probReal_compl_eq_one_sub ms] at a
  have e : ∑ k ∈ Ico (-(m : ℤ)) m, 1 * cellMass c k = 2 * ∑ i ∈ range m, cellMass c i := by
    clear a hμ ms
    induction m with
    | zero => simp
    | succ n ih =>
      have s : Ico (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) = insert (-(n : ℤ) - 1) (insert (n : ℤ) (Ico (-(n : ℤ)) n)) := by
        ext z; simp only [mem_Ico, mem_insert]; push_cast; omega
      rw [s, sum_insert (by simp only [mem_Ico, mem_insert]; omega), sum_insert (by simp), ih, sum_range_succ, cellMass_neg hc]; ring
  have := sum_le_sum fun i hi => hμ i (mem_range.1 hi)
  linarith
/-- Running sums. -/
def running : ℕ → List ℕ → List ℕ
  | s, [] => [s]
  | s, a :: l => force (s + a) fun t => s :: running t l
theorem running_getD (s : ℕ) (l : List ℕ) (m : ℕ) (hm : m ≤ l.length) : (running s l).getD m 0 = s + ∑ i ∈ range m, l.getD i 0 := by
  induction l generalizing s m with
  | nil => obtain rfl : m = 0 := by simpa using hm
           simp [running]
  | cons a l ih =>
    simp only [running, force_eq]
    cases m with
    | zero => simp
    | succ m => rw [List.getD_cons_succ, ih _ _ (by simpa using hm), sum_range_succ']; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega
/-- An upper bound on `10^12` times the chance that `|ξ| > m c`, where `λ = c²/2` and `cn ≤ 10^12 c / √(2π)`. -/
def tailAt (lam : ℚ) (cn n m : ℕ) : ℕ := 10 ^ 12 - 2 * cn * (running 0 (massTab (2 ^ 64) lam 14 n)).getD (min m n) 0 / 2 ^ 64
theorem tailAt_le {lam : ℚ} {c : ℝ} (hc : 0 < c) (e : c ^ 2 / 2 = lam) {cn n : ℕ} (hn : 2 * lam * n ≤ 3 / 5)
    (hcn : (cn : ℝ) ≤ 10 ^ 12 * (c / √(2 * Real.pi))) (m : ℕ) : γ1.real {ξ | m * c < |ξ|} ≤ tailAt lam cn n m / 10 ^ 12 := by
  have mono : γ1.real {ξ | m * c < |ξ|} ≤ γ1.real {ξ | (min m n : ℕ) * c < |ξ|} := measureReal_mono fun x (hx : m * c < |x|) =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_left ..)) hc.le) hx
  refine mono.trans ((tail_abs_le hc _ _ fun i hi => massTab_le_cell (S := 2 ^ 64) (by norm_num) hc e (t := 14) (by norm_num) hn
    (hi.trans_le (min_le_right ..))).trans ?_)
  rw [tailAt, running_getD _ _ _ (by rw [massTab_length]; exact min_le_right ..), zero_add, ← mul_sum, ← sum_div, ← Nat.cast_sum]
  generalize ∑ i ∈ range (min m n), (massTab (2 ^ 64) lam 14 n).getD i 0 = s
  have a : ((10 ^ 12 : ℕ) : ℝ) - (2 * cn * s / 2 ^ 64 : ℕ) ≤ (10 ^ 12 - 2 * cn * s / 2 ^ 64 : ℕ) := by
    rw [sub_le_iff_le_add, ← Nat.cast_add]; exact Nat.cast_le.2 le_tsub_add
  have b : ((2 * cn * s / 2 ^ 64 : ℕ) : ℝ) ≤ 2 * cn * s / (2 ^ 64 : ℕ) := Nat.cast_div_le.trans_eq (by push_cast; rfl)
  have s0 : (0 : ℝ) ≤ s / (2 ^ 64 : ℕ) := by positivity
  have := mul_le_mul_of_nonneg_right hcn s0
  rw [mul_div_assoc] at b
  rw [le_div_iff₀ (by norm_num)]
  rw [Nat.cast_pow, Nat.cast_ofNat] at a
  linarith
/-- The entries of a list, with `10^7` beyond its end. -/
def lvl (l : List ℕ) (k : ℕ) : ℕ := l.getD k (10 ^ 7)
def Rising (l : List ℕ) : Prop := l.length = 198 ∧ ∀ k < 198, lvl l k ≤ lvl l (k + 1)
instance (l : List ℕ) : Decidable (Rising l) := by unfold Rising; infer_instance
theorem Rising.top {l : List ℕ} (h : Rising l) {k : ℕ} (hk : 198 ≤ k) : lvl l k = 10 ^ 7 := List.getD_eq_default _ _ (h.1 ▸ hk)
theorem Rising.mono {l : List ℕ} (h : Rising l) : Monotone (lvl l) := monotone_nat_of_le_succ fun k => by
  rcases lt_or_ge k 198 with c | c
  exacts [h.2 k c, by rw [h.top c, h.top (by omega)]]
def abel (l : List ℕ) (tl : ℕ → ℕ) (r k : ℕ) : ℕ :=
  lvl l k ^ r * 10 ^ 12 + ∑ m ∈ range (198 - k), (lvl l (k + m + 1) ^ r - lvl l (k + m) ^ r) * tl m
theorem abel_le {l : List ℕ} (h : Rising l) {ρ : ℝ} (hρ : 0 < ρ) {tl : ℕ → ℕ}
    (ht : ∀ m : ℕ, γ1.real {ξ | m * (1 / (20 * ρ)) < |ξ|} ≤ tl m / 10 ^ 12) (r : ℕ) {k : ℕ} (hk : k ≤ 198) :
    ∫⁻ ξ, ENNReal.ofReal (stepEnv l (k / 20 + ρ * |ξ|)) ^ r ∂γ1 ≤ .ofReal (abel l tl r k / (10 ^ 12 * (10 ^ 7) ^ r)) := by
  set w : ℕ → ℝ := fun m => (lvl l (k + m + 1) : ℝ) ^ r - (lvl l (k + m) : ℝ) ^ r
  have le (m : ℕ) : lvl l (k + m) ^ r ≤ lvl l (k + m + 1) ^ r := Nat.pow_le_pow_left (h.mono (Nat.le_succ _)) r
  have w0 (m : ℕ) : 0 ≤ w m := sub_nonneg.2 (by exact_mod_cast le m)
  have ms (m : ℕ) : MeasurableSet {ξ : ℝ | m * (1 / (20 * ρ)) < |ξ|} := measurableSet_lt measurable_const continuous_abs.measurable
  set F : ℝ → ℝ := fun ξ => (lvl l k : ℝ) ^ r + ∑ m ∈ range (198 - k), w m * {ξ : ℝ | m * (1 / (20 * ρ)) < |ξ|}.indicator 1 ξ
  have i (m : ℕ) : Integrable (fun ξ => w m * {ξ : ℝ | m * (1 / (20 * ρ)) < |ξ|}.indicator 1 ξ) γ1 :=
    ((integrable_const 1).indicator (ms m)).const_mul _
  have iF : Integrable F γ1 := (integrable_const _).add (integrable_finsetSum _ fun m _ => i m)
  have pt (ξ : ℝ) : (lvl l ⌈20 * (k / 20 + ρ * |ξ|)⌉₊ : ℝ) ^ r ≤ F ξ := by
    set n := ⌈20 * (k / 20 + ρ * |ξ|)⌉₊
    have a : lvl l n ≤ lvl l (k + min (n - k) (198 - k)) := by
      rcases le_total n 198 with c | c
      · exact h.mono (by omega)
      · rw [h.top c, h.top (by omega)]
    have b : ((lvl l (k + min (n - k) (198 - k)) : ℝ)) ^ r = (lvl l k : ℝ) ^ r + ∑ m ∈ range (min (n - k) (198 - k)), w m := by
      have := sum_range_sub (fun m => (lvl l (k + m) : ℝ) ^ r) (min (n - k) (198 - k))
      simp only [w, add_assoc] at *; rw [this]; simp
    refine (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 a) r).trans (b.trans_le (add_le_add_right ?_ _))
    refine le_trans (sum_le_sum fun m hm => le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right (n - k) _))
      fun m _ _ => mul_nonneg (w0 m) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have c : k + m < n := by have := mem_range.1 hm; omega
    have d := Nat.lt_ceil.1 c
    rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | m * (1 / (20 * ρ)) < |ξ|} from ?_), Pi.one_apply, mul_one]
    show m * (1 / (20 * ρ)) < |ξ|
    rw [mul_one_div, div_lt_iff₀ (by positivity)]; push_cast at d; nlinarith
  have F0 (ξ : ℝ) : 0 ≤ F ξ := le_trans (by positivity) (pt ξ)
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (F ξ / (10 ^ 7) ^ r) ∂γ1 := lintegral_mono fun ξ => by
        simp only [stepEnv]
        rw [← ENNReal.ofReal_pow (by positivity), div_pow]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pt ξ) (by positivity))
    _ = .ofReal (∫ ξ, F ξ / (10 ^ 7) ^ r ∂γ1) :=
        (ofReal_integral_eq_lintegral_ofReal (iF.div_const _) (ae_of_all _ fun ξ => div_nonneg (F0 ξ) (by positivity))).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_div, ← div_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun m _ => i m), integral_finsetSum _ fun m _ => i m, abel]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_indicator_one (ms _)]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, add_div,
        mul_div_cancel_right₀ _ (by norm_num), sum_div]
      refine add_le_add_right (sum_le_sum fun m _ => ?_) _
      rw [Nat.cast_mul, Nat.cast_sub (le m), mul_div_assoc, Nat.cast_pow, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (ht m) (w0 m)
end AllLive.Witness
