import Quantum.Proof.Compressed.LiftCell

/-! # Schur's bound and the levels -/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

/-- Cauchy-Schwarz for a sum over three indices. -/
theorem cs3 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (a b : X → Y → Z → ℝ) :
    ∑ x, ∑ y, ∑ z, a x y z * b x y z ≤
      √(∑ x, ∑ y, ∑ z, a x y z ^ 2) * √(∑ x, ∑ y, ∑ z, b x y z ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (X × Y × Z))
    (fun p => a p.1 p.2.1 p.2.2) (fun p => b p.1 p.2.1 p.2.2)
  simpa only [Fintype.sum_prod_type] using this

/-- A sum over edges at the cell j, taken by the larger database. -/
theorem sum_edges (j : C) (H : DB C V → V → ℝ) :
    ∑ E : DB C V, (if E j = none then ∑ u, H E u else 0) =
      ∑ D : DB C V, ∑ u, if D j = some u then H (D.drop j) u else 0 := by
  rw [sum_split j (fun D : DB C V => ∑ u, if D j = some u then H (D.drop j) u else 0)]
  refine sum_congr rfl fun E _ => ?_
  split_ifs with hE
  · have h1 : ∀ u, (E.put j u) j = some u := fun u => by simp [DB.put]
    simp [hE, h1, drop_put E j _ hE]
  · rfl

theorem chance_eq (S : Set V) :
    (chance S : ℝ) = (∑ u, if u ∈ S then 1 else 0) / Fintype.card V := by
  simp only [chance, sum_boole]
  rw [Set.ncard_eq_toFinset_card' S]
  push_cast
  congr 3
  ext u; simp

theorem Bil.schur [Nonempty V] (Ed : DB C V → C → V → Prop) (v : DB C V → C → ℝ) (γ ρ : ℝ)
    (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hpos : ∀ E j u, Ed E j u → E j = none ∧ 0 < v (E.put j u) j)
    (hcol : ∀ E j, ∑ u, (if Ed E j u then 1 / (Fintype.card V * v (E.put j u) j) else 0) ≤ γ)
    (hrow : ∀ D : DB C V, ∑ j, (if ∃ u, D j = some u ∧ Ed (D.drop j) j u then v D j else 0) ≤ ρ) :
    Bil Ed √(γ * ρ) := by
  intro x y hx hy
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have cs := cs3 (fun E j u => if Ed E j u then x E j / √(Fintype.card V * v (E.put j u) j) else 0)
    (fun E j u => if Ed E j u then √(v (E.put j u) j) * y (E.put j u) else 0)
  have a1 : ∑ E, ∑ j, ∑ u, (if Ed E j u then x E j / √(Fintype.card V * v (E.put j u) j) else 0) ^ 2
      ≤ γ * ∑ E, ∑ j, x E j ^ 2 := by
    simp only [mul_sum]
    refine sum_le_sum fun E _ => sum_le_sum fun j _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hcol E j) (sq_nonneg _))
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h
    · have := (hpos E j u h).2
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    · simp
  have a2 : ∑ E, ∑ j, ∑ u, (if Ed E j u then √(v (E.put j u) j) * y (E.put j u) else 0) ^ 2 ≤
      ρ * ∑ D, y D ^ 2 := by
    have : ∀ j, ∑ E, ∑ u, (if Ed E j u then √(v (E.put j u) j) * y (E.put j u) else 0) ^ 2 =
        ∑ D : DB C V, (if ∃ u, D j = some u ∧ Ed (D.drop j) j u then v D j else 0) * y D ^ 2 := by
      intro j
      have e1 : ∀ E : DB C V,
          ∑ u, (if Ed E j u then √(v (E.put j u) j) * y (E.put j u) else 0) ^ 2 =
          if E j = none then
            ∑ u, (if Ed E j u then v (E.put j u) j * y (E.put j u) ^ 2 else 0) else 0 := by
        intro E
        split_ifs with hE
        · refine sum_congr rfl fun u _ => ?_
          split_ifs with h
          · rw [mul_pow, Real.sq_sqrt (hpos E j u h).2.le]
          · simp
        · exact sum_eq_zero fun u _ => by rw [if_neg fun h => hE (hpos E j u h).1]; simp
      simp only [e1]
      rw [sum_edges]
      refine sum_congr rfl fun D _ => ?_
      cases hD : D j with
      | none => simp
      | some u =>
        have : (D.drop j).put j u = D := by simp [DB.put, DB.drop, ← hD]
        simp [this]
    rw [sum_comm]
    simp only [this]
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun D _ => by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrow D) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (cs.trans ?_)
  · refine sum_congr rfl fun E _ => sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
    split_ifs with h
    · have := Real.sqrt_pos.mpr (hpos E j u h).2
      have := Real.sqrt_pos.mpr hM
      rw [Real.sqrt_mul hM.le]; field_simp
    · simp
  · refine (mul_le_mul (Real.sqrt_le_sqrt a1) (Real.sqrt_le_sqrt a2) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hγ, Real.sqrt_mul hρ, Real.sqrt_mul hγ]; ring

theorem Bil.mono {Ed Ed' : DB C V → C → V → Prop} {g g' : ℝ} (h : Bil Ed g)
    (hE : ∀ E j u, Ed' E j u → Ed E j u) (hg : g ≤ g') : Bil Ed' g' := by
  intro x y hx hy
  refine le_trans ?_ ((h x y hx hy).trans (by gcongr))
  refine sum_le_sum fun E _ => sum_le_sum fun j _ => sum_le_sum fun u _ => ?_
  have := hx E j
  have := hy (E.put j u)
  by_cases h' : Ed' E j u
  · simp [h', hE E j u h']
  · simp only [h', if_false]; split_ifs <;> positivity

theorem Bil.union {Ed Ed' : DB C V → C → V → Prop} {g g' : ℝ} (A : DB C V → Prop) (h : Bil Ed √g)
    (h' : Bil Ed' √g') (hg : 0 ≤ g) (hg' : 0 ≤ g') (hA : ∀ E j u, Ed E j u → A (E.put j u))
    (hA' : ∀ E j u, Ed' E j u → ¬ A (E.put j u)) :
    Bil (fun E j u => Ed E j u ∨ Ed' E j u) √(g + g') := by
  intro x y hx hy
  have b1 := h x (fun D => if A D then y D else 0) hx fun D => by split_ifs <;> simp [hy]
  have b2 := h' x (fun D => if A D then 0 else y D) hx fun D => by split_ifs <;> simp [hy]
  set Y1 := ∑ D, (if A D then y D else 0) ^ 2 with hY1
  set Y2 := ∑ D, (if A D then 0 else y D) ^ 2 with hY2
  have e : ∑ D, y D ^ 2 = Y1 + Y2 := by
    rw [hY1, hY2, ← sum_add_distrib]
    exact sum_congr rfl fun D _ => by split_ifs <;> simp
  have p1 : 0 ≤ Y1 := by positivity
  have p2 : 0 ≤ Y2 := by positivity
  have cs : √g * √Y1 + √g' * √Y2 ≤ √(g + g') * √(Y1 + Y2) := by
    rw [← Real.sqrt_mul (add_nonneg hg hg')]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.sq_sqrt hg, Real.sq_sqrt hg', Real.sq_sqrt p1, Real.sq_sqrt p2,
      sq_nonneg (√g * √Y2 - √g' * √Y1)]
  refine le_trans (le_of_eq ?_) ((add_le_add b1 b2).trans ?_)
  · simp only [← sum_add_distrib]
    refine sum_congr rfl fun E _ => sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
    by_cases h1 : Ed E j u
    · have : ¬ Ed' E j u := fun h2 => hA' E j u h2 (hA E j u h1)
      simp [h1, this, hA E j u h1]
    · by_cases h2 : Ed' E j u
      · simp [h1, h2, hA' E j u h2]
      · simp [h1, h2]
  · rw [e]
    nlinarith [mul_le_mul_of_nonneg_left cs (Real.sqrt_nonneg (∑ E, ∑ j, x E j ^ 2))]

theorem form_as_sum (om : DB C V → ℝ) (T : Finset C) (φ : DB C V → ℂ) :
    form om T φ = ∑ E : DB C V, ∑ j, ∑ u, if j ∈ T ∧ E j = none then
      (om E - om (E.put j u)) * (2 * (conj (φ E) * φ (E.put j u)).re) / √(Fintype.card V)
      else 0 := by
  refine sum_congr rfl fun E _ => ?_
  rw [← sum_filter_add_sum_filter_not univ (· ∈ T)]
  rw [sum_eq_zero (s := univ.filter fun j => ¬ j ∈ T) (fun j hj => by simp [(mem_filter.mp hj).2]),
    add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun j hj => ?_
  by_cases h : E j = none <;>
    simp only [h, hj, and_self, and_false, if_true, if_false, sum_const_zero]

theorem form_level [Nonempty V] (A : DB C V → Prop) (Rc : DB C V) (s : ℕ) (g r : ℝ)
    (hr : 0 ≤ r) (hc : Bil (Cre A Rc s) g) (hrem : Rem A Rc r) (T : Finset C) (φ : DB C V → ℂ)
    (hT : ∀ j ∈ T, Rc j = none) (hφ : ∀ D, φ D ≠ 0 → D.AtMost s) :
    |form (fun D => if A D then 1 else 0) T φ| ≤ 2 * √(∑ D, if A D then ‖φ D‖ ^ 2 else 0) *
      (g * √(bot T φ) + r * T.card * √(∑ D, ‖φ D‖ ^ 2)) := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have hS := Real.sqrt_pos.mpr hM
  have b1 := hc (fun E j => if j ∈ T ∧ E j = none then ‖φ E‖ else 0)
    (fun D => if A D then ‖φ D‖ else 0) (fun E j => by split_ifs <;> simp)
    (fun D => by split_ifs <;> simp)
  have e1 : ∑ E : DB C V, ∑ j, (if j ∈ T ∧ E j = none then ‖φ E‖ else 0) ^ 2 = bot T φ := by
    refine sum_congr rfl fun E _ => ?_
    rw [← sum_subset (subset_univ T) (fun j _ hj => by simp [hj])]
    exact sum_congr rfl fun j hj => by simp [hj]
  have e2 : ∑ D : DB C V, (if A D then ‖φ D‖ else 0) ^ 2 = ∑ D, if A D then ‖φ D‖ ^ 2 else 0 := by
    simp
  rw [e1, e2] at b1
  set N := ∑ D, if A D then ‖φ D‖ ^ 2 else 0 with hN
  let P : DB C V → C → V → Prop := fun E j u => j ∈ T ∧ E j = none ∧ A E ∧ ¬ A (E.put j u)
  have b2 := cs3 (fun E j u => if P E j u then ‖φ E‖ / √(Fintype.card V) else 0)
    (fun E j u => if P E j u then ‖φ (E.put j u)‖ else 0)
  have a1 : ∑ E, ∑ j, ∑ u, (if P E j u then ‖φ E‖ / √(Fintype.card V) else 0) ^ 2 ≤
      T.card * r ^ 2 * N := by
    rw [hN, mul_sum]
    refine sum_le_sum fun E _ => ?_
    rw [← sum_subset (subset_univ T) (fun j _ hj => by simp [P, hj])]
    refine (sum_le_card_nsmul _ _ (r ^ 2 * if A E then ‖φ E‖ ^ 2 else 0) fun j hj => ?_).trans
      (by simp [mul_assoc])
    by_cases h : E j = none ∧ A E
    · have := hrem E j (hT j hj) h.1 h.2
      rw [chance_eq] at this
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (by positivity))
      simp only [P, hj, h.1, h.2, true_and, if_true, Set.mem_ofPred_eq, sum_div, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      split_ifs
      · simp
      · rw [div_pow, Real.sq_sqrt hM.le]; ring
    · rw [sum_eq_zero fun u _ => by rw [if_neg fun hp => h ⟨hp.2.1, hp.2.2.1⟩]; simp]
      split_ifs <;> positivity
  have a2 : ∑ E, ∑ j, ∑ u, (if P E j u then ‖φ (E.put j u)‖ else 0) ^ 2 ≤
      T.card * ∑ D, ‖φ D‖ ^ 2 := by
    rw [sum_comm, ← sum_subset (subset_univ T) (fun j _ hj => by simp [P, hj])]
    refine (sum_le_card_nsmul _ _ (∑ D, ‖φ D‖ ^ 2) fun j hj => ?_).trans (by simp)
    rw [sum_split j (fun D => ‖φ D‖ ^ 2)]
    refine sum_le_sum fun E _ => ?_
    split_ifs with hE
    · refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun u _ => ?_)
      split_ifs <;> simp
    · exact le_of_eq (sum_eq_zero fun u _ => by simp [P, hE])
  have b3 : √(∑ E, ∑ j, ∑ u, (if P E j u then ‖φ E‖ / √(Fintype.card V) else 0) ^ 2) *
      √(∑ E, ∑ j, ∑ u, (if P E j u then ‖φ (E.put j u)‖ else 0) ^ 2) ≤
      √N * (r * T.card * √(∑ D, ‖φ D‖ ^ 2)) := by
    refine (mul_le_mul (Real.sqrt_le_sqrt a1) (Real.sqrt_le_sqrt a2) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hr]
    linear_combination (r * √N * √(∑ D, ‖φ D‖ ^ 2)) *
      Real.mul_self_sqrt (show (0 : ℝ) ≤ T.card by positivity)
  rw [form_as_sum]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (add_le_add b1 (b2.trans b3))
    (by norm_num : (0 : ℝ) ≤ 2)) (le_of_eq (by ring)))
  simp only [← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun E _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)))
  have hre : |(conj (φ E) * φ (E.put j u)).re| ≤ ‖φ E‖ * ‖φ (E.put j u)‖ :=
    (Complex.abs_re_le_norm _).trans (by simp)
  by_cases h1 : j ∈ T ∧ E j = none
  · by_cases h2 : A E <;> by_cases h3 : A (E.put j u)
    · simp [h2, h3, P, Cre]
    · simp only [h1, h2, h3, P, Cre, and_self, if_true, if_false, not_true, not_false_iff,
        and_false, sub_zero, one_mul, zero_add, abs_div, abs_mul, abs_of_pos hS, abs_two]
      rw [div_le_iff₀ hS]
      field_simp
      linarith
    · by_cases h4 : φ (E.put j u) = 0
      · simp [h4]
      · simp only [h1, h2, h3, P, Cre, hT j h1.1, hφ _ h4, and_self, if_true, if_false,
          not_true, not_false_iff, and_false, zero_sub, add_zero, mul_zero, abs_div, abs_mul,
          abs_of_pos hS, abs_two, abs_neg, abs_one, one_mul]
        rw [div_le_iff₀ hS]
        field_simp
        linarith
    · simp [h2, h3, P, Cre]
  · simp only [h1, if_false, abs_zero]
    split_ifs <;> positivity

end Compressed
