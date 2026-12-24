import Quantum.Proof.Compressed.LiftTurn

/-! # One cell of the database

These lemmas split the amplitudes at one cell. They bound the parts in which the cell is empty or
held, and show which databases a turn or a measurement reaches. -/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

theorem cell_zero_some (u' u : V) : cell V 0 (some u') u = if u' = u then 1 else 0 := by
  simp [cell]

theorem cell_zero_none (u : V) : cell V 0 none u = 0 := by simp [cell]

/-- The amplitudes at cell j come from those with j at the angle 0, through j's own matrix. -/
theorem comp_split (θ : C → ℝ) (f : (C → V) → ℂ) (E : DB C V) (j : C) (o : Option V) :
    comp θ f (Function.update E j o) =
      ∑ u, (cell V (θ j) o u : ℝ) * comp (Function.update θ j 0) f (E.put j u) := by
  have e : ∀ h : C → V, ∏ c ∈ univ.erase j, cell V (Function.update θ j 0 c) (E c) (h c) =
      ∏ c ∈ univ.erase j, cell V (θ c) (E c) (h c) := fun h =>
    prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
  simp only [comp, DB.put, prod_update, Function.update_self, cell_zero_some, e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single (h j) (fun u _ hu => by simp [hu]) (by simp)]
  simp only [if_true]
  push_cast; ring

/-- A sum over functions, with the value at j averaged. -/
theorem sum_avg [Nonempty V] (j : C) (a : (C → V) → ℂ) (f : (C → V) → ℂ)
    (ha : ∀ h u, a (Function.update h j u) = a h) : ∑ h, a h * avg j f h = ∑ h, a h * f h := by
  have hM : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have swap : ∑ h : C → V, ∑ u : V, a h * f (Function.update h j u) =
      ∑ h : C → V, ∑ _u : V, a h * f h := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_bijective (fun p => (Function.update p.1 j p.2, p.1 j))
      (Function.Involutive.bijective fun p => by simp) _ _ fun p => by simp [ha]
  simp only [avg, ← mul_div_assoc, mul_sum, ← sum_div, swap]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp

theorem comp_at (θ : C → ℝ) (f : (C → V) → ℂ) (D : DB C V) (j : C) :
    comp θ f D = ∑ h : C → V, ((∏ c ∈ univ.erase j, cell V (θ c) (D c) (h c) : ℝ) : ℂ) *
      (cell V (θ j) (D j) (h j) : ℝ) * f h := by
  unfold comp
  refine sum_congr rfl fun h _ => ?_
  rw [← prod_erase_mul univ _ (mem_univ j)]
  push_cast; ring

theorem erase_update (θ : C → ℝ) (D : DB C V) (j : C) (h : C → V) (u : V) :
    ∏ c ∈ univ.erase j, cell V (θ c) (D c) (Function.update h j u c) =
      ∏ c ∈ univ.erase j, cell V (θ c) (D c) (h c) :=
  prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]

/-- The part of the state in which j is empty is at most sin² (θ j) times the part of f that does not read j. -/
theorem bot_le [Nonempty V] (θ : C → ℝ) (f : (C → V) → ℂ) (j : C) :
    ∑ E : DB C V, (if E j = none then ‖comp θ f E‖ ^ 2 else 0) ≤
      Real.sin (θ j) ^ 2 * flat j f := by
  have key : ∀ E : DB C V, E j = none → comp θ f E =
      (Real.sin (θ j) : ℝ) * comp (Function.update θ j (Real.pi / 2)) (avg j f) E := by
    intro E hE
    have e : ∀ h : C → V,
        ∏ c ∈ univ.erase j, cell V (Function.update θ j (Real.pi / 2) c) (E c) (h c) =
        ∏ c ∈ univ.erase j, cell V (θ c) (E c) (h c) := fun h =>
      prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
    rw [comp_at θ f E j, comp_at _ _ E j]
    simp only [hE, cell, Function.update_self, Real.sin_pi_div_two]
    have e' := e
    simp only [cell] at e'
    simp only [e']
    rw [sum_avg j _ f (fun h u => by
      have := erase_update θ E j h u
      simp only [cell] at this
      rw [this]), mul_sum]
    refine sum_congr rfl fun h _ => ?_
    push_cast; ring
  rw [flat, ← comp_iso (Function.update θ j (Real.pi / 2)) (avg j f), mul_sum]
  refine sum_le_sum fun E _ => ?_
  split_ifs with hE
  · rw [key E hE, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · positivity

omit [Fintype C] in
theorem avg_update (j : C) (f : (C → V) → ℂ) (h : C → V) (u : V) :
    avg j f (Function.update h j u) = avg j f h := by simp [avg]

/-- At the angle pi/2, the part of the state in which j is held is at most the part that reads j. -/
theorem held_le [Nonempty V] (θ : C → ℝ) (f : (C → V) → ℂ) (j : C) (hj : θ j = Real.pi / 2) :
    ∑ E : DB C V, (if E j = none then ∑ u, ‖comp θ f (E.put j u)‖ ^ 2 else 0) ≤ rough j f := by
  have hM : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ (E : DB C V) u, comp θ (avg j f) (E.put j u) = 0 := by
    intro E u
    rw [comp_at θ _ _ j]
    have := sum_avg j (fun h => ((∏ c ∈ univ.erase j, cell V (θ c) (E.put j u c) (h c) : ℝ) : ℂ) *
      avg j f h) (fun h => (cell V (θ j) (E.put j u j) (h j) : ℝ))
      (fun h u' => by rw [erase_update, avg_update])
    have z : ∀ h, avg j (fun h : C → V => ((cell V (θ j) (E.put j u j) (h j) : ℝ) : ℂ)) h = 0 := by
      intro h
      simp only [avg, DB.put, Function.update_self, cell, hj, Real.cos_pi_div_two]
      push_cast
      simp only [sum_sub_distrib, apply_ite Complex.ofReal]
      simp
    simp only [z, mul_zero, sum_const_zero] at this
    rw [this]
    exact sum_congr rfl fun h _ => by ring
  have sub : ∀ D, comp θ (fun h => f h - avg j f h) D = comp θ f D - comp θ (avg j f) D := by
    intro D; simp only [comp, mul_sub, sum_sub_distrib]
  rw [rough, ← comp_iso θ, sum_split j (fun D => ‖comp θ (fun h => f h - avg j f h) D‖ ^ 2)]
  refine sum_le_sum fun E _ => ?_
  split_ifs
  · simp only [sub (E.put j _), key, sub_zero]
    exact le_add_of_nonneg_left (by positivity)
  · exact le_rfl

/-- At the angle 0 the cell shows the function's value, so a measurement of the value cuts D. -/
theorem comp_cut (θ : C → ℝ) (f : (C → V) → ℂ) (j : C) (v : V) (hj : θ j = 0) (D : DB C V) :
    comp θ (fun h => if h j = v then f h else 0) D = if D j = some v then comp θ f D else 0 := by
  rw [comp_at θ _ D j, comp_at θ f D j, hj]
  cases hD : D j with
  | none => simp [cell_zero_none]
  | some u =>
    simp only [cell_zero_some, Option.some.injEq]
    split_ifs with huv
    · refine sum_congr rfl fun h _ => ?_
      by_cases e : h j = v
      · simp [e]
      · simp [e, huv, Ne.symm e]
    · refine sum_eq_zero fun h _ => ?_
      by_cases e : h j = v
      · simp [e, huv]
      · simp [e]

/-- Phases on cells at the angle 0 are diagonal on databases: "chi commutes with C". -/
theorem comp_phase [Nonempty V] (θ : C → ℝ) (f : (C → V) → ℂ) (ph : C → V → ℂ)
    (h1 : ∀ c u, ‖ph c u‖ = 1) (h0 : ∀ c, θ c ≠ 0 → ∀ u, ph c u = 1) (D : DB C V) :
    ‖comp θ (fun h => (∏ c, ph c (h c)) * f h) D‖ = ‖comp θ f D‖ := by
  let v0 : V := Classical.arbitrary V
  have key : comp θ (fun h => (∏ c, ph c (h c)) * f h) D =
      (∏ c, ph c ((D c).getD v0)) * comp θ f D := by
    simp only [comp, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    by_cases hz : ∏ c, cell V (θ c) (D c) (h c) = 0
    · simp [hz]
    · have : ∀ c, ph c (h c) = ph c ((D c).getD v0) := by
        intro c
        by_cases ht : θ c = 0
        · have hc : cell V (θ c) (D c) (h c) ≠ 0 := fun e => hz (prod_eq_zero (mem_univ c) e)
          rw [ht] at hc
          cases hD : D c with
          | none => simp [hD, cell_zero_none] at hc
          | some u =>
            have : u = h c := by simpa [hD, cell_zero_some] using hc
            simp [this]
        · simp [h0 c ht]
      simp only [this]; ring
  rw [key, norm_mul, norm_prod]
  simp [h1]

/-- A turn of one cell moves amplitude only between databases that agree off that cell. -/
theorem comp_support_one [Nonempty V] (θ : C → ℝ) (j : C) (t : ℝ) (f : (C → V) → ℂ) (D' : DB C V)
    (hD : comp (Function.update θ j t) f D' ≠ 0) :
    ∃ o, comp θ f (Function.update D' j o) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hD
  have z : ∀ u, comp (Function.update θ j 0) f (D'.put j u) = 0 := by
    intro u
    have : ∑ o, ((cell V (θ j) o u : ℝ) : ℂ) * comp θ f (Function.update D' j o) =
        comp (Function.update θ j 0) f (D'.put j u) := by
      simp only [comp_split θ f D' j, mul_sum]
      rw [sum_comm]
      simp only [← mul_assoc, ← sum_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, cell_iso]
      rw [sum_eq_single u (fun u' _ hu => by simp [Ne.symm hu]) (by simp)]
      simp
    rw [← this]
    simp [hc]
  have := comp_split (Function.update θ j t) f D' j (D' j)
  rw [Function.update_eq_self, Function.update_idem] at this
  rw [this]
  simp [z]

/-- A turn of the cells of T moves amplitude only between databases that agree off T. -/
theorem comp_support [Nonempty V] (θ θ' : C → ℝ) (T : Finset C) (hθ : ∀ c ∉ T, θ c = θ' c)
    (f : (C → V) → ℂ) (D' : DB C V) (hD : comp θ' f D' ≠ 0) :
    ∃ D, comp θ f D ≠ 0 ∧ ∀ c ∉ T, D c = D' c := by
  induction T using Finset.induction_on generalizing θ' D' with
  | empty =>
    have : θ = θ' := funext fun c => hθ c (by simp)
    exact ⟨D', this ▸ hD, fun _ _ => rfl⟩
  | insert j T _ ih =>
    have e : θ' = Function.update (Function.update θ' j (θ j)) j (θ' j) := by simp
    rw [e] at hD
    obtain ⟨o, ho⟩ := comp_support_one _ j _ f D' hD
    obtain ⟨D, h1, h2⟩ := ih (Function.update θ' j (θ j)) (fun c hc => by
      by_cases hcj : c = j
      · simp [hcj]
      · rw [Function.update_of_ne hcj]; exact hθ c (by simp [hcj, hc])) _ ho
    refine ⟨D, h1, fun c hc => ?_⟩
    simp only [mem_insert, not_or] at hc
    rw [h2 c hc.2, Function.update_of_ne hc.1]

/-- The measured database holds the record. -/
theorem within_of_rho {Rc : DB C V} {Ψ : B → (C → V) → ℂ} (hA : Agrees Rc Ψ) (D : DB C V)
    (hD : rho (angle Rc) Ψ D ≠ 0) : Rc.Within D := by
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hD
  have hb' : comp (angle Rc) (Ψ b) D ≠ 0 := fun e => hb (by simp [e])
  obtain ⟨h, _, hh⟩ := exists_ne_zero_of_sum_ne_zero hb'
  intro c u hc
  have h1 := hA b h (right_ne_zero_of_mul hh) c u hc
  have h2 : cell V (angle Rc c) (D c) (h c) ≠ 0 := fun e =>
    left_ne_zero_of_mul hh (by rw [prod_eq_zero (mem_univ c) e]; simp)
  have h3 : angle Rc c = 0 := by simp [angle, hc]
  rw [h3] at h2
  cases hDc : D c with
  | none => simp [hDc, cell_zero_none] at h2
  | some u' =>
    have : u' = h c := by simpa [hDc, cell_zero_some] using h2
    rw [this, h1]

/-- A sum over functions, as the mean over the value at j. -/
theorem sum_fibre [Nonempty V] (j : C) (F : (C → V) → ℝ) :
    ∑ h, F h = ∑ h, (∑ u, F (Function.update h j u)) / Fintype.card V := by
  have hM : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have swap : ∑ h : C → V, ∑ u : V, F (Function.update h j u) = ∑ h : C → V, ∑ _u : V, F h := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_bijective (fun p => (Function.update p.1 j p.2, p.1 j))
      (Function.Involutive.bijective fun p => by simp) _ _ fun p => by simp
  rw [← sum_div, swap]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp

omit [Fintype V] in
theorem phase_update (ph : C → V → ℂ) (h : C → V) (j : C) (u : V) :
    ∏ c, ph c (Function.update h j u c) = (∏ c ∈ univ.erase j, ph c (h c)) * ph j u := by
  rw [← prod_erase_mul univ _ (mem_univ j)]
  congr 1
  · exact prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
  · simp

/-- A layer with no phase on cell j leaves the part that reads j as it was. -/
theorem rough_phase (f : (C → V) → ℂ) (ph : C → V → ℂ) (h1 : ∀ c u, ‖ph c u‖ = 1) (j : C)
    (hj : ∀ u, ph j u = 1) : rough j (fun h => (∏ c, ph c (h c)) * f h) = rough j f := by
  refine sum_congr rfl fun h _ => ?_
  have e : ∏ c, ph c (h c) = ∏ c ∈ univ.erase j, ph c (h c) := by
    rw [← prod_erase_mul univ _ (mem_univ j), hj, mul_one]
  simp only [avg, phase_update, hj, mul_one, ← mul_sum, mul_div_assoc]
  rw [e, ← mul_sub, norm_mul, norm_prod]
  simp [h1]

/-- A measurement at another cell leaves the part that reads c as it was, summed over outcomes. -/
theorem rough_cut (f : (C → V) → ℂ) (j c : C) (hc : c ≠ j) :
    ∑ v, rough c (fun h => if h j = v then f h else 0) = rough c f := by
  simp only [rough]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp only [avg, Function.update_of_ne hc.symm]
  rw [sum_eq_single (h j) (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
  simp

end Compressed
