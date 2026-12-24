import Quantum.Proof.Compressed.LiftSchur
import Quantum.Proof.Compressed.LiftTurn
/-! # A quarter turn of many cells, on any vector of databases

The cells of T turn together. The root of the weight on a set moves at the rate of the entering edges, and the vector need
not come from a state on tables. -/
set_option linter.unusedSectionVars false
open Classical Finset
open scoped ComplexConjugate
namespace Compressed
variable {C V : Type} [Fintype C] [Fintype V] [Nonempty V]

/-- The turn of one cell by the angle t, on the empty symbol too. -/
noncomputable def rot (V : Type) [Fintype V] (t : ℝ) (a : Option V) : Option V → ℝ
  | some u => cell V t a u
  | none => match a with | none => Real.cos t | some _ => -(Real.sin t / √(Fintype.card V))
noncomputable def rot' (V : Type) [Fintype V] (t : ℝ) (a b : Option V) : ℝ :=
  if a = none then ∑ u, rot V t (some u) b / √(Fintype.card V) else -(rot V t none b / √(Fintype.card V))
theorem rot_hasDerivAt (t : ℝ) (a b : Option V) : HasDerivAt (fun t => rot V t a b) (rot' V t a b) t := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  rcases b with _ | u <;> rcases a with _ | u'
  · refine (Real.hasDerivAt_cos t).congr_deriv ?_
    simp only [rot', rot, if_true, sum_const, card_univ, nsmul_eq_mul, neg_div, div_div, Real.mul_self_sqrt hM.le]
    field_simp
  · exact (((Real.hasDerivAt_sin t).div_const _).neg).congr_deriv (by simp [rot', rot])
  · exact (cell_hasDerivAt t none u).congr_deriv (by simp [rot', rot, cell'_none])
  · exact (cell_hasDerivAt t (some u') u).congr_deriv (by simp [rot', rot, cell'_some])
noncomputable def entry (T : Finset C) (t : ℝ) (c : C) (a b : Option V) : ℝ := if c ∈ T then rot V t a b else if a = b then 1 else 0
noncomputable def spin (T : Finset C) (t : ℝ) (χ : DB C V → ℂ) (D : DB C V) : ℂ := ∑ E : DB C V, ((∏ c, entry T t c (D c) (E c) : ℝ) : ℂ) * χ E
theorem entry_update (T : Finset C) (t : ℝ) (D E : DB C V) (j : C) (o : Option V) :
    ∏ c, entry T t c (Function.update D j o c) (E c) = (∏ c ∈ univ.erase j, entry T t c (D c) (E c)) * entry T t j o (E j) := by
  rw [← prod_erase_mul univ _ (mem_univ j)]
  congr 1
  · exact prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
  · simp
theorem spin_hasDerivAt (T : Finset C) (χ : DB C V → ℂ) (D : DB C V) (t : ℝ) :
    HasDerivAt (fun t => spin T t χ D) (gen T (spin T t χ) D) t := by
  have hc (E : DB C V) (c : C) : HasDerivAt (fun t => entry T t c (D c) (E c)) (if c ∈ T then rot' V t (D c) (E c) else 0) t := by
    by_cases hT : c ∈ T
    · simpa [entry, hT] using rot_hasDerivAt t (D c) (E c)
    · simpa [entry, hT] using hasDerivAt_const t (if D c = E c then (1 : ℝ) else 0)
  have := HasDerivAt.fun_sum (u := univ) fun E _ =>
    ((HasDerivAt.fun_finsetProd (u := univ) fun c _ => hc E c).ofReal_comp).mul_const (χ E)
  refine HasDerivAt.congr_deriv this (Eq.symm ?_)
  simp only [gen, smul_eq_mul, mul_ite, mul_zero, sum_ite_mem, univ_inter, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have e (a b) : entry T t j a b = rot V t a b := if_pos hj
  cases hD : D j with
  | none =>
    simp only [if_true, spin, DB.put, entry_update, e, rot', sum_div, mul_sum, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun u _ => ?_
    push_cast; ring
  | some u' =>
    simp only [reduceCtorEq, if_false, spin, DB.drop, entry_update, e, rot', sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun E _ => ?_
    push_cast; ring
theorem weight_hasDerivAt (om : DB C V → ℝ) (T : Finset C) (χ : DB C V → ℂ) (t : ℝ) :
    HasDerivAt (fun t => ∑ D, om D * ‖spin T t χ D‖ ^ 2) (form om T (spin T t χ)) t := by
  rw [← sum_gen_eq_form]
  refine HasDerivAt.fun_sum fun D _ => ((spin_hasDerivAt T χ D t).norm_sq.const_mul (om D)).congr_deriv ?_
  simp [Complex.inner, mul_comm]
theorem spin_zero (T : Finset C) (χ : DB C V → ℂ) : spin T 0 χ = χ := funext fun D => by
  have e (c a b) : entry (V := V) T 0 c a b = if a = b then 1 else 0 := by
    unfold entry; split_ifs <;> rcases a with _ | a <;> rcases b with _ | b <;> simp_all [rot, cell]
  rw [spin, sum_eq_single D]
  · simp [e]
  · intro E _ h
    obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ c) (by rw [e, if_neg hc.symm])]; simp
  · simp
theorem norm_spin (T : Finset C) (χ : DB C V → ℂ) (t : ℝ) : ∑ D, ‖spin T t χ D‖ ^ 2 = ∑ D, ‖χ D‖ ^ 2 := by
  have d (t) : HasDerivAt (fun t => ∑ D, ‖spin T t χ D‖ ^ 2) 0 t := by simpa [form] using weight_hasDerivAt (fun _ => 1) T χ t
  rw [is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0, spin_zero]
theorem spin_gain (A : DB C V → Prop) (s : ℕ) {g : ℝ} (hg : 0 ≤ g) (hc : Bil (Cre A (fun _ => none) s) g)
    (stay : ∀ E j u, E j = none → A E → A (E.put j u)) (T : Finset C) (χ : DB C V → ℂ)
    (hs : ∀ E, χ E ≠ 0 → ∀ D : DB C V, (∀ c ∉ T, D c = E c) → D.AtMost s) :
    √(∑ D, if A D then ‖spin T (Real.pi / 2) χ D‖ ^ 2 else 0) ≤
      √(∑ D, if A D then ‖χ D‖ ^ 2 else 0) + g * √T.card * √(∑ D, ‖χ D‖ ^ 2) * (Real.pi / 2) := by
  have := sqrt_turn (fun t => ∑ D, (if A D then 1 else 0) * ‖spin T t χ D‖ ^ 2) _ 0 (g * √T.card * √(∑ D, ‖χ D‖ ^ 2))
    (weight_hasDerivAt _ T χ) (fun t => sum_nonneg fun D _ => by positivity) le_rfl (by positivity) fun t _ => by
      have sup (D : DB C V) (h : spin T t χ D ≠ 0) : D.AtMost s := by
        obtain ⟨E, -, hE⟩ := exists_ne_zero_of_sum_ne_zero h
        refine hs E (right_ne_zero_of_mul hE) D fun c hc => by_contra fun n => left_ne_zero_of_mul hE ?_
        rw [prod_eq_zero (mem_univ c) (by rw [entry, if_neg hc, if_neg n])]; simp
      have b : bot T (spin T t χ) ≤ T.card * ∑ D, ‖χ D‖ ^ 2 := by
        rw [← norm_spin T χ t, mul_sum]
        refine sum_le_sum fun E _ => (sum_le_card_nsmul _ _ (‖spin T t χ E‖ ^ 2) fun j _ => ?_).trans_eq (nsmul_eq_mul _ _)
        split_ifs; exacts [le_rfl, sq_nonneg _]
      refine (form_level A (fun _ => none) s g 0 le_rfl hc (fun E j _ h a => ?_) T _ (fun _ _ => rfl) sup).trans ?_
      · simp [chance_eq, stay E j _ h a]
      · have := Real.sqrt_le_sqrt b
        rw [Real.sqrt_mul (Nat.cast_nonneg _)] at this
        simp only [ite_mul, one_mul, zero_mul, add_zero, zero_add, mul_assoc]
        gcongr
  simp only [ite_mul, one_mul, zero_mul, spin_zero, zero_add] at this
  linarith [(abs_le.1 this).2]
/-- With a share μ of entering values, and at most κ cells of entry for each database, the rate is sqrt(μ κ). -/
theorem bil_of (A : DB C V → Prop) (s : ℕ) {μ κ : ℝ} (hμ : 0 ≤ μ) (hκ : 0 ≤ κ)
    (col : ∀ (E : DB C V) j, E j = none → ¬ A E → (∃ u, (E.put j u).AtMost s) →
      (∑ u, if A (E.put j u) then (1 : ℝ) else 0) / Fintype.card V ≤ μ)
    (row : ∀ D, A D → ((univ.filter fun j => ¬ A (D.drop j)).card : ℝ) ≤ κ) : Bil (Cre A (fun _ => none) s) √(μ * κ) := by
  refine Bil.schur _ (fun _ _ => 1) μ κ hμ hκ (fun E j u h => ⟨h.2.1, one_pos⟩) (fun E j => ?_) fun D => ?_
  · by_cases k : ∃ u, Cre A (fun _ => none) s E j u
    · obtain ⟨u, h⟩ := k
      refine le_trans ?_ (col E j h.2.1 h.2.2.2.1 ⟨u, h.2.2.1⟩)
      rw [sum_div]
      refine sum_le_sum fun v _ => ?_
      split_ifs with a b b
      exacts [by simp, (b a.2.2.2.2).elim, by positivity, by simp]
    · rw [sum_eq_zero fun u _ => if_neg fun h => k ⟨u, h⟩]; exact hμ
  · by_cases a : A D
    · refine le_trans ?_ (row D a)
      rw [card_filter]; push_cast
      refine sum_le_sum fun j _ => ?_
      by_cases y : A (D.drop j)
      · rw [if_neg fun ⟨u, h⟩ => h.2.2.2.2.1 y]; positivity
      · rw [if_pos y]; split_ifs <;> norm_num
    · refine (sum_eq_zero fun j _ => if_neg ?_).trans_le hκ
      rintro ⟨u, h, e⟩
      have := e.2.2.2.2
      rw [DB.put, DB.drop, Function.update_idem, ← h, Function.update_eq_self] at this
      exact a this
end Compressed
