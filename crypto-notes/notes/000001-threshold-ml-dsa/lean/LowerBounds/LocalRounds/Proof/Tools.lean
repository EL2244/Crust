import LowerBounds.LocalRounds.Statement
import Common.Tools.Mean
import Common.Tools.GaussVec
/-! # Chances, counts of strings, independent events and one step of concavity -/
noncomputable section
namespace LowerBounds.LocalRounds
open Common Finset
open scoped Classical ENNReal NNReal
variable {α β : Type}

theorem chance_eq (p : PMF α) (E : α → Prop) : chance p E = (mean p fun a => ind (E a)).toReal := by
  rw [chance, mean_ind]
theorem ofReal_chance (p : PMF α) (E : α → Prop) : ENNReal.ofReal (chance p E) = mean p fun a => ind (E a) := by
  rw [chance_eq, ENNReal.ofReal_toReal (mean_ind_ne_top p E)]
theorem chance_nonneg (p : PMF α) (E : α → Prop) : 0 ≤ chance p E := ENNReal.toReal_nonneg
theorem chance_le_one (p : PMF α) (E : α → Prop) : chance p E ≤ 1 := by
  rw [chance_eq]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one p E)
theorem chance_congr (p : PMF α) {E E' : α → Prop} (h : ∀ a, E a ↔ E' a) : chance p E = chance p E' := by
  rw [show E = E' from funext fun a => propext (h a)]
theorem chance_split (p : PMF α) (E F : α → Prop) :
    chance p E = chance p (fun a => E a ∧ F a) + chance p fun a => E a ∧ ¬ F a := by
  simp only [chance_eq]
  rw [← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← mean_add]
  congr 2; funext a; by_cases E a <;> by_cases F a <;> simp [ind, *]
theorem chance_true (p : PMF α) : chance p (fun _ => True) = 1 := by simp [chance_eq]
theorem chance_not (p : PMF α) (E : α → Prop) : chance p (fun a => ¬ E a) = 1 - chance p E := by
  have := chance_split p (fun _ => True) E
  simp only [true_and, chance_true] at this; linarith

theorem mean_tsum (p : PMF α) (g : β → α → ℝ≥0∞) : mean p (fun a => ∑' v, g v a) = ∑' v, mean p (g v) := by
  unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem tsum_ind_eq (b : β) (E : Prop) : ∑' v, ind (E ∧ b = v) = ind E := by
  rw [tsum_eq_single b fun v hv => ind_neg fun h => hv h.2.symm]; simp

/-- Independent events have independent complements. -/
theorem chance_none {ι : Type} (p : PMF α) (B : α → ι → Prop)
    (h : ∀ J : Finset ι, chance p (fun r => ∀ j ∈ J, B r j) = ∏ j ∈ J, chance p (B · j)) (J' : Finset ι) :
    ∀ J : Finset ι, Disjoint J J' → chance p (fun r => (∀ j ∈ J, B r j) ∧ ∀ j ∈ J', ¬ B r j) =
      (∏ j ∈ J, chance p (B · j)) * ∏ j ∈ J', (1 - chance p (B · j)) := by
  induction J' using Finset.induction_on with
  | empty => intro J _; simpa using h J
  | insert a J' ha ih =>
    intro J hJ
    have haJ : a ∉ J := fun m => (disjoint_left.1 hJ m) (mem_insert_self _ _)
    have h1 := ih J (hJ.mono_right (subset_insert _ _))
    have h2 := ih (insert a J) (by
      rw [disjoint_insert_left]; exact ⟨ha, hJ.mono_right (subset_insert _ _)⟩)
    have h3 := chance_split p (fun r => (∀ j ∈ J, B r j) ∧ ∀ j ∈ J', ¬ B r j) (B · a)
    rw [chance_congr p (E' := fun r => (∀ j ∈ insert a J, B r j) ∧ ∀ j ∈ J', ¬ B r j)
        (E := fun r => ((∀ j ∈ J, B r j) ∧ ∀ j ∈ J', ¬ B r j) ∧ B r a) (fun r => by simp only [forall_mem_insert]; tauto),
      chance_congr p (E' := fun r => (∀ j ∈ J, B r j) ∧ ∀ j ∈ insert a J', ¬ B r j)
        (E := fun r => ((∀ j ∈ J, B r j) ∧ ∀ j ∈ J', ¬ B r j) ∧ ¬ B r a) (fun r => by simp only [forall_mem_insert]; tauto),
      h1, h2, prod_insert haJ] at h3
    rw [prod_insert ha]; linear_combination -h3

theorem chance_some_le {ι : Type} (p : PMF α) (B : α → ι → Prop) {π : ℝ} (hπ : π ≤ 1) (hB : ∀ j, chance p (B · j) ≤ π)
    (h : ∀ J : Finset ι, chance p (fun r => ∀ j ∈ J, B r j) = ∏ j ∈ J, chance p (B · j)) (J : Finset ι) :
    chance p (fun r => ∃ j ∈ J, B r j) ≤ 1 - (1 - π) ^ #J := by
  have h1 := chance_none p B h J ∅ (disjoint_empty_left _)
  have h2 := chance_not p fun r => ∃ j ∈ J, B r j
  rw [chance_congr p (E' := fun r => (∀ j ∈ (∅ : Finset ι), B r j) ∧ ∀ j ∈ J, ¬ B r j) (fun r => by simp), h1] at h2
  have h3 : (1 - π) ^ #J ≤ ∏ j ∈ J, (1 - chance p (B · j)) := by
    rw [← prod_const]; exact prod_le_prod₀ (fun _ _ => by linarith) fun j _ => by linarith [hB j]
  simp only [prod_empty, one_mul] at h2; linarith

theorem tsum_ind_le_card [Fintype β] (S : Set α) (f : α → β) (hf : Set.InjOn f S) :
    ∑' a, ind (a ∈ S) ≤ Fintype.card β := by
  have fin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) hf
  rw [tsum_eq_sum (s := fin.toFinset) fun a ha => ind_neg (by simpa using ha)]
  rw [sum_congr rfl fun a ha => ind_pos (by simpa using ha), sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) (by simpa using hf)

/-- A prefix-free set holds at most `2^y` strings of at most `y` bits. -/
theorem count_strings (U : Set (List Bool)) (hU : ∀ m ∈ U, ∀ m' ∈ U, m <+: m' → m = m') (y : ℝ) :
    ∑' m, ind (m ∈ U ∧ (m.length : ℝ) ≤ y) ≤ .ofReal (2 ^ y) := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [tsum_congr (g := fun _ => 0) fun m => ind_neg fun h => by linarith [h.2, Nat.cast_nonneg (α := ℝ) m.length]]; simp
  have key : ∀ m ∈ U, ∀ m' ∈ U, m.length ≤ m'.length → m'.length ≤ ⌊y⌋₊ →
      (fun i : Fin ⌊y⌋₊ => m.getD i false) = (fun i : Fin ⌊y⌋₊ => m'.getD i false) → m = m' := by
    intro m hm m' hm' l l' e
    refine hU m hm m' hm' (List.prefix_iff_getElem.2 ⟨l, fun i hi => ?_⟩)
    have := congrFun e ⟨i, by omega⟩
    simpa [List.getD_eq_getElem?_getD, hi, lt_of_lt_of_le hi l] using this
  have := tsum_ind_le_card {m | m ∈ U ∧ (m.length : ℝ) ≤ y} (fun m => fun i : Fin ⌊y⌋₊ => m.getD i false) (by
    intro m hm m' hm' e
    rcases le_total m.length m'.length with l | l
    · exact key m hm.1 m' hm'.1 l (Nat.le_floor hm'.2) e
    · exact (key m' hm'.1 m hm.1 l (Nat.le_floor hm.2) e.symm).symm)
  refine this.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hy)

/-- The function `1 - a^x` is concave, so its mean is at most its value at the mean. -/
theorem mean_concave (p : PMF α) (L : α → ℕ) {a c : ℝ} (ha : a ∈ Set.Icc 0 1) (hc : 0 < c)
    (hb : mean p (fun w => L w) ≠ ⊤) :
    mean p (fun w => .ofReal (1 - a ^ ((L w + 64) / c))) ≤ .ofReal (1 - a ^ (((mean p fun w => L w).toReal + 64) / c)) := by
  set b := (mean p fun w => (L w : ℝ≥0∞)).toReal with hbdef
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  rcases ha.1.eq_or_lt with rfl | ha0
  · rw [Real.zero_rpow (by positivity), sub_zero, ENNReal.ofReal_one]
    exact mean_le_one _ fun w => ENNReal.ofReal_le_one.2 (by linarith [Real.rpow_nonneg le_rfl ((L w + 64) / c)])
  set x₀ := (b + 64) / c
  have hlog : Real.log a ≤ 0 := Real.log_nonpos ha.1 ha.2
  set κ := -(a ^ x₀ * Real.log a) / c with hκ
  have hp : 0 < a ^ x₀ := Real.rpow_pos_of_pos ha0 _
  have hκ0 : 0 ≤ κ := div_nonneg (by nlinarith) hc.le
  have h1 : a ^ x₀ ≤ 1 := Real.rpow_le_one ha.1 ha.2 (by positivity)
  have pt : ∀ w, ENNReal.ofReal (1 - a ^ ((L w + 64) / c)) + .ofReal (κ * b) ≤ .ofReal (1 - a ^ x₀) + .ofReal κ * L w := by
    intro w
    have h2 : a ^ (((L w : ℝ) + 64) / c) ≤ 1 := Real.rpow_le_one ha.1 ha.2 (by positivity)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hκ0, ← ENNReal.ofReal_add (by linarith) (by positivity),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ((L w : ℝ) + 64) / c = x₀ + (L w - b) / c := by simp only [x₀]; ring
    have h3 := Real.add_one_le_exp (Real.log a * ((L w - b) / c))
    rw [e, Real.rpow_add ha0, Real.rpow_def_of_pos ha0 ((L w - b) / c)]
    have h4 := mul_le_mul_of_nonneg_left h3 hp.le
    have e2 : κ * L w - κ * b = -(a ^ x₀ * (Real.log a * ((L w - b) / c))) := by rw [hκ]; ring
    nlinarith
  have := mean_mono p fun w _ => pt w
  rw [mean_add_const, mean_add, mean_const, mean_mul, ← ENNReal.ofReal_toReal hb, ← hbdef, ← ENNReal.ofReal_mul hκ0] at this
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this

end LowerBounds.LocalRounds
