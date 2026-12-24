import Quantum.Proof.Compressed.LiftDefs

/-!
# The turn of a cell

The map to databases keeps norms. Its derivative in the angle gives the rate of a potential as a sum
over edges. Two facts of real analysis close the file.
-/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B : Type} [Fintype C] [Fintype V] [Fintype B]

theorem card_pos' [Nonempty V] : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos

/-- The columns of a cell's matrix are orthonormal at each angle. -/
theorem cell_iso [Nonempty V] (t : ℝ) (u u' : V) :
    ∑ o, cell V t o u * cell V t o u' = if u = u' then 1 else 0 := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have hs : √(Fintype.card V : ℝ) * √(Fintype.card V : ℝ) = Fintype.card V :=
    Real.mul_self_sqrt hM.le
  have h1 : ∀ x : V, ∑ y : V, (if y = x then (1 : ℝ) else 0) = 1 := by intro x; simp
  have h2 : ∑ y : V, (if y = u then (1 : ℝ) else 0) * (if y = u' then 1 else 0) =
      if u = u' then 1 else 0 := by
    simp [eq_comm]
  rw [Fintype.sum_option]
  simp only [cell]
  set k := (1 - Real.cos t) / (Fintype.card V : ℝ) with hk
  have h3 : ∑ y : V, ((if y = u then (1 : ℝ) else 0) - k) * ((if y = u' then 1 else 0) - k) =
      (if u = u' then 1 else 0) - 2 * k + Fintype.card V * k ^ 2 := by
    have : ∀ y : V, ((if y = u then (1 : ℝ) else 0) - k) * ((if y = u' then 1 else 0) - k) =
        (if y = u then (1 : ℝ) else 0) * (if y = u' then 1 else 0) -
          k * (if y = u then (1 : ℝ) else 0) - k * (if y = u' then (1 : ℝ) else 0) + k ^ 2 := by
      intro y; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    simp
    ring
  rw [h3, div_mul_div_comm, hs, hk]
  have := Real.sin_sq_add_cos_sq t
  field_simp
  nlinarith [this]

/-- The map to databases keeps the squared norm, as it is a product of such matrices over cells. -/
theorem comp_iso [Nonempty V] (θ : C → ℝ) (f : (C → V) → ℂ) :
    ∑ D : DB C V, ‖comp θ f D‖ ^ 2 = ∑ h, ‖f h‖ ^ 2 := by
  have key : ∀ h h' : C → V, ∑ D : DB C V,
      (∏ c, cell V (θ c) (D c) (h c)) * ∏ c, cell V (θ c) (D c) (h' c) =
        if h = h' then 1 else 0 := by
    intro h h'
    simp only [← Finset.prod_mul_distrib]
    have := Finset.prod_univ_sum (fun _ : C => (univ : Finset (Option V)))
      (fun c o => cell V (θ c) o (h c) * cell V (θ c) o (h' c))
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp only [cell_iso]
    rw [Finset.prod_boole]
    simp [funext_iff]
  have e1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    intro z; rw [Complex.conj_mul']; push_cast; rfl
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, e1]
  simp only [comp, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  have : ∀ h' : C → V, ∑ D : DB C V,
      ((∏ c, cell V (θ c) (D c) (h' c) : ℝ) : ℂ) * conj (f h') *
        (((∏ c, cell V (θ c) (D c) (h c) : ℝ) : ℂ) * f h) =
      (if h' = h then 1 else 0) * (conj (f h') * f h) := by
    intro h'
    have hk := congrArg (fun r : ℝ => (r : ℂ)) (key h' h)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hk
    have hk' : (((if h' = h then 1 else 0 : ℝ)) : ℂ) = if h' = h then 1 else 0 := by
      split_ifs <;> simp
    rw [← hk', ← hk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  simp only [this]
  simp

/-- A sum over databases, split at the cell j. -/
theorem sum_split {M : Type} [AddCommMonoid M] (j : C) (F : DB C V → M) :
    ∑ D, F D = ∑ E : DB C V, if E j = none then F E + ∑ u, F (E.put j u) else 0 := by
  have h1 : ∑ D, F D = ∑ D : DB C V, ∑ o : Option V, if D j = o then F D else 0 := by simp
  rw [h1, Finset.sum_comm, Fintype.sum_option]
  have h2 : ∀ u : V, (∑ D : DB C V, if D j = some u then F D else 0) =
      ∑ E : DB C V, if E j = none then F (E.put j u) else 0 := by
    intro u
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun D _ => D.drop j) (fun E _ => E.put j u) ?_ ?_ ?_ ?_ ?_
    · intro D _; simp [DB.drop]
    · intro E _; simp [DB.put]
    · intro D hD
      have : D j = some u := by simpa using hD
      simp [DB.put, DB.drop, ← this]
    · intro E hE
      have : E j = none := by simpa using hE
      simp [DB.put, DB.drop, ← this]
    · intro D hD
      have : D j = some u := by simpa using hD
      simp [DB.put, DB.drop, ← this]
  simp only [h2]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  split_ifs <;> simp

/-- The derivative of one cell's entry in its angle. -/
noncomputable def cell' (V : Type) [Fintype V] (t : ℝ) : Option V → V → ℝ
  | none, _ => Real.cos t / √(Fintype.card V)
  | some _, _ => -(Real.sin t / Fintype.card V)

theorem cell_hasDerivAt (t : ℝ) (o : Option V) (u : V) :
    HasDerivAt (fun t => cell V t o u) (cell' V t o u) t := by
  cases o with
  | none => exact (Real.hasDerivAt_sin t).div_const _
  | some u' =>
    have := (((Real.hasDerivAt_cos t).const_sub 1).div_const (Fintype.card V : ℝ)).const_sub
      (if u' = u then (1 : ℝ) else 0)
    simpa [cell, cell'] using this

theorem cell'_none [Nonempty V] (t : ℝ) (u : V) :
    cell' V t none u = ∑ u', cell V t (some u') u / √(Fintype.card V) := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  simp only [cell, cell', ← Finset.sum_div, Finset.sum_sub_distrib]
  simp
  field_simp
  ring

theorem cell'_some [Nonempty V] (t : ℝ) (u' u : V) :
    cell' V t (some u') u = -(cell V t none u / √(Fintype.card V)) := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  simp only [cell, cell', div_div, Real.mul_self_sqrt hM.le]

noncomputable def gen (T : Finset C) (φ : DB C V → ℂ) (D : DB C V) : ℂ :=
  ∑ j ∈ T, if D j = none then ∑ u : V, φ (D.put j u) / (√(Fintype.card V) : ℝ)
    else -(φ (D.drop j) / (√(Fintype.card V) : ℝ))

theorem prod_update (θ : C → ℝ) (D : DB C V) (j : C) (o : Option V) (h : C → V) :
    ∏ c, cell V (θ c) (Function.update D j o c) (h c) =
      (∏ c ∈ univ.erase j, cell V (θ c) (D c) (h c)) * cell V (θ j) o (h j) := by
  rw [← Finset.prod_erase_mul univ _ (mem_univ j)]
  congr 1
  · refine Finset.prod_congr rfl fun c hc => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  · simp

/-- When the cells of T turn together, the amplitudes move by the generator. -/
theorem comp_hasDerivAt [Nonempty V] (θ : C → ℝ) (T : Finset C) (f : (C → V) → ℂ) (D : DB C V)
    (t : ℝ) : HasDerivAt (fun t => comp (turn θ T t) f D) (gen T (comp (turn θ T t) f) D) t := by
  have hc : ∀ (h : C → V) (c : C), HasDerivAt (fun t => cell V (turn θ T t c) (D c) (h c))
      (if c ∈ T then cell' V t (D c) (h c) else 0) t := by
    intro h c
    by_cases hT : c ∈ T
    · simpa [turn, hT] using cell_hasDerivAt t (D c) (h c)
    · simpa [turn, hT] using hasDerivAt_const t (cell V (θ c) (D c) (h c))
  have hp : ∀ h : C → V, HasDerivAt
      (fun t => ((∏ c, cell V (turn θ T t c) (D c) (h c) : ℝ) : ℂ) * f h)
      (((∑ j, (∏ c ∈ univ.erase j, cell V (turn θ T t c) (D c) (h c)) •
        (if j ∈ T then cell' V t (D j) (h j) else 0) : ℝ) : ℂ) * f h) t := fun h =>
    ((HasDerivAt.fun_finsetProd (u := univ) fun c _ => hc h c).ofReal_comp).mul_const (f h)
  have := HasDerivAt.fun_sum (u := univ) fun h _ => hp h
  refine HasDerivAt.congr_deriv this (Eq.symm ?_)
  simp only [gen, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
    Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ht : turn θ T t j = t := by simp [turn, hj]
  cases hD : D j with
  | none =>
    simp only [if_true, comp, DB.put, prod_update, ht, cell'_none, Finset.sum_div, Finset.mul_sum,
      Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => ?_
    push_cast; ring
  | some u' =>
    simp only [reduceCtorEq, if_false, comp, DB.drop, prod_update, ht, cell'_some, Finset.sum_div,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast; ring

omit [Fintype C] [Fintype V] in
theorem drop_put (E : DB C V) (j : C) (u : V) (hE : E j = none) : (E.put j u).drop j = E := by
  simp [DB.put, DB.drop, ← hE]

/-- Each edge appears once from each end, so the rate reads only differences of om along edges. -/
theorem sum_gen_eq_form (om : DB C V → ℝ) (T : Finset C) (φ : DB C V → ℂ) :
    ∑ D, om D * (2 * (conj (φ D) * gen T φ D).re) = form om T φ := by
  simp only [gen, form, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_split j]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hE : E j = none
  · simp only [hE, if_true, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : (E.put j u) j ≠ none := by simp [DB.put]
    simp only [h1, if_false, drop_put E j u hE]
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  · simp [hE]

theorem pot_hasDerivAt [Nonempty V] (om : DB C V → ℝ) (θ : C → ℝ) (T : Finset C)
    (f : (C → V) → ℂ) (t : ℝ) :
    HasDerivAt (fun t => ∑ D, om D * ‖comp (turn θ T t) f D‖ ^ 2)
      (form om T (comp (turn θ T t) f)) t := by
  rw [← sum_gen_eq_form]
  refine HasDerivAt.fun_sum fun D _ => ?_
  have := (comp_hasDerivAt θ T f D t).norm_sq.const_mul (om D)
  refine HasDerivAt.congr_deriv this ?_
  simp [Complex.inner, mul_comm]

/-- A function whose square root moves at rate al sin t + be on a quarter turn. -/
theorem sqrt_turn (F F' : ℝ → ℝ) (al be : ℝ) (hF : ∀ t, HasDerivAt F (F' t) t)
    (h0 : ∀ t, 0 ≤ F t) (hal : 0 ≤ al) (hbe : 0 ≤ be)
    (hb : ∀ t ∈ Set.Icc 0 (Real.pi / 2), |F' t| ≤ 2 * √(F t) * (al * Real.sin t + be)) :
    |√(F (Real.pi / 2)) - √(F 0)| ≤ al + be * (Real.pi / 2) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have main : ∀ ε > 0, ∀ σ : ℝ, |σ| = 1 →
      σ * √(F (Real.pi / 2) + ε) - σ * √(F 0 + ε) ≤ al + be * (Real.pi / 2) := by
    intro ε hε σ hσ
    have hd : ∀ t, HasDerivAt (fun t => σ * √(F t + ε)) (σ * (F' t / (2 * √(F t + ε)))) t :=
      fun t => (((hF t).add_const ε).sqrt (by have := h0 t; positivity)).const_mul σ
    have hB : ∀ t, HasDerivAt (fun t => σ * √(F 0 + ε) + (al * (1 - Real.cos t) + be * t))
        (al * Real.sin t + be) t := by
      intro t
      have := ((((Real.hasDerivAt_cos t).const_sub 1).const_mul al).add
        ((hasDerivAt_id t).const_mul be)).const_add (σ * √(F 0 + ε))
      simpa using this
    have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := Real.pi / 2)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (by simp) (fun t _ => (hB t).continuousAt.continuousWithinAt)
      (fun t _ => (hB t).hasDerivWithinAt)
      (fun t ht => by
        have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
          (by linarith [ht.2, Real.pi_pos])
        have hpos : 0 < √(F t + ε) := Real.sqrt_pos.mpr (by have := h0 t; positivity)
        have hle : √(F t) ≤ √(F t + ε) := Real.sqrt_le_sqrt (by linarith)
        have h1 := hb t ⟨ht.1, ht.2.le⟩
        have hr : 0 ≤ al * Real.sin t + be := by positivity
        calc σ * (F' t / (2 * √(F t + ε))) ≤ |σ * (F' t / (2 * √(F t + ε)))| := le_abs_self _
          _ = |F' t| / (2 * √(F t + ε)) := by
            rw [abs_mul, hσ, one_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * √(F t + ε))]
          _ ≤ al * Real.sin t + be := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith)
      (Set.right_mem_Icc.mpr hpi)
    simp only [Real.cos_pi_div_two] at this
    linarith
  have lim : ∀ σ : ℝ, |σ| = 1 →
      σ * √(F (Real.pi / 2)) - σ * √(F 0) ≤ al + be * (Real.pi / 2) := by
    intro σ hσ
    have hc : Continuous fun ε : ℝ => σ * √(F (Real.pi / 2) + ε) - σ * √(F 0 + ε) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [add_zero] at ht
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => main ε hε σ hσ)
  rw [abs_le]
  have a1 := lim 1 (by simp)
  have a2 := lim (-1) (by simp)
  constructor <;> linarith

end Compressed
