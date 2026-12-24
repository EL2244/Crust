import Quantum.Proof.WalkCallSlice
/-! # First classical calls -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

/-- The parts on the empty symbol at j weigh at most the whole state. -/
theorem empty_le (Rc : DB C V) (j : C) (Ψ : St B C V) :
    ∑ p : B × DB C V, (if p.2 j = none then ‖comp (angle Rc) (Ψ p.1) p.2‖ else 0) ^ 2 ≤ nrm Ψ := by
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun b _ => ?_
  rw [← comp_iso (angle Rc) (Ψ b)]
  exact sum_le_sum fun E _ => by split_ifs <;> simp
/-- On a slice outside A, values in L1 add in roots, values in L2 add in squares, and values in L3 leave. -/
theorem call_three (A : DB C V → Prop) (A' : V → DB C V → Prop) (Rc : DB C V) (j : C) (U : ℕ) (L1 L2 L3 : DB C V → Set V)
    (g ε : ℝ) (hj : Rc j = none) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hE : ∀ E : DB C V, E j = none → Rc.Within E → Loose Rc E U →
      (A E ∧ (∀ u, A (E.put j u)) ∧ L2 E = ∅ ∧ L3 E = ∅) ∨
      (Disjoint (L1 E) (L2 E) ∧ Disjoint (L1 E) (L3 E) ∧ Disjoint (L2 E) (L3 E) ∧
        (∀ u ∈ L1 E ∪ L2 E ∪ L3 E, A (E.put j u)) ∧ (∀ u, A' u (E.put j u) → u ∈ L1 E ∪ L2 E) ∧
        (chance (L1 E) : ℝ) ≤ g ∧ (chance (L2 E) : ℝ) ≤ ε))
    (Ψ : St B C V) (hA : Agrees Rc Ψ) (hT : Thin Rc U Ψ) :
    √(∑ v, pot (ind (A' v)) (Rc.put j v) (cut j v Ψ) + weight Rc j L3 Ψ) ≤
      √(pot (ind A) Rc Ψ + (ε * nrm Ψ + 2 * √(ε * weight Rc j L2 Ψ * nrm Ψ))) + √g * √(nrm Ψ) := by
  let φ : B × DB C V → ℂ := fun p => comp (angle Rc) (Ψ p.1) p.2
  let w : Set V → B × DB C V → ℝ := fun L p => ∑ u, if u ∈ L then ‖comp (angle Rc) (Ψ p.1) (p.2.put j u)‖ ^ 2 else 0
  let n : B × DB C V → ℝ := fun p => if p.2 j = none then ‖φ p‖ else 0
  let y : B × DB C V → ℝ := fun p => if p.2 j = none then w (L2 p.2) p else 0
  let L : B × DB C V → ℝ := fun p => (if p.2 j = none then
    ∑ u, ind (A' u) (p.2.put j u) * ‖turned Rc j Ψ p.1 p.2 u‖ ^ 2 else 0) + if p.2 j = none then w (L3 p.2) p else 0
  let R : B × DB C V → ℝ := fun p => if p.2 j = none then ind A p.2 * ‖φ p‖ ^ 2 +
    ∑ u, ind A (p.2.put j u) * ‖comp (angle Rc) (Ψ p.1) (p.2.put j u)‖ ^ 2 else 0
  have one : ∀ p, ∃ a t : ℝ, 0 ≤ a ∧ 0 ≤ t ∧ L p ≤ (√a + √g * n p) ^ 2 + t ∧
      a + t ≤ R p + (ε * n p ^ 2 + 2 * √ε * (n p * √(y p))) := by
    rintro ⟨b, E⟩
    by_cases h : E j = none
    · simp only [L, R, n, y, w, φ, h, if_true, ind]
      by_cases hz : ∀ u, turned Rc j Ψ b E u = 0
      · exact ⟨0, 0, le_rfl, le_rfl, by simp [hz, comp_held Rc j hj, comp_empty Rc j hj Ψ b E h],
          by simp [hz, comp_held Rc j hj, comp_empty Rc j hj Ψ b E h]⟩
      · obtain ⟨u0, hu0⟩ := not_forall.mp hz
        obtain ⟨hW, hL⟩ := rest_ok Rc j hj U Ψ hA hT b E h u0 hu0
        exact slice_three (turned Rc j Ψ b E) (A E) (fun u => A (E.put j u)) (fun u => A' u (E.put j u)) (L1 E) (L2 E)
          (L3 E) g ε hε (hE E h hW hL) _ _ (comp_empty Rc j hj Ψ b E h) (comp_held Rc j hj Ψ b E)
    · exact ⟨0, 0, le_rfl, le_rfl, by simp [L, n, h], by simp [R, n, h]⟩
  choose a t ha ht h1 h2 using one
  have n0 : ∀ p, 0 ≤ n p := fun p => by simp only [n]; split_ifs <;> positivity
  have y0 : ∀ p, 0 ≤ y p := fun p => by
    simp only [y, w]; split_ifs
    · exact sum_nonneg fun u _ => by split_ifs <;> positivity
    · exact le_rfl
  have key := sum_items univ L R a t (fun p => √g * n p) (fun p => ε * n p ^ 2 + 2 * √ε * (n p * √(y p)))
    (fun p _ => ha p) (fun p _ => ht p) (fun p _ => mul_nonneg (Real.sqrt_nonneg _) (n0 p)) (fun p _ => h1 p)
    fun p _ => h2 p
  have eL : ∑ p, L p = ∑ v, pot (ind (A' v)) (Rc.put j v) (cut j v Ψ) + weight Rc j L3 Ψ := by
    rw [pot_after, weight_eq, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have eR : ∑ p, R p = pot (ind A) Rc Ψ := by rw [pot_before _ _ j, Fintype.sum_prod_type]
  have ey : ∑ p, √(y p) ^ 2 = weight Rc j L2 Ψ := by
    rw [sum_congr rfl fun p _ => Real.sq_sqrt (y0 p), weight_eq, Fintype.sum_prod_type]
  have en : ∑ p, n p ^ 2 ≤ nrm Ψ := empty_le Rc j Ψ
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ n fun p => √(y p)
  rw [ey] at cs
  have hW : 0 ≤ weight Rc j L2 Ψ := ey ▸ sum_nonneg fun p _ => sq_nonneg _
  have e1 : ∑ p, (ε * n p ^ 2 + 2 * √ε * (n p * √(y p))) ≤ ε * nrm Ψ + 2 * √(ε * weight Rc j L2 Ψ * nrm Ψ) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Real.sqrt_mul (mul_nonneg hε hW), Real.sqrt_mul hε]
    have c1 : ∑ p, n p * √(y p) ≤ √(nrm Ψ) * √(weight Rc j L2 Ψ) := cs.trans (by gcongr)
    have c2 := mul_le_mul_of_nonneg_left c1 (Real.sqrt_nonneg ε)
    have c3 := mul_le_mul_of_nonneg_left en hε
    nlinarith
  have e2 : √(∑ p, (√g * n p) ^ 2) ≤ √g * √(nrm Ψ) := by
    rw [← Real.sqrt_mul hg]
    refine Real.sqrt_le_sqrt ?_
    simp only [mul_pow, Real.sq_sqrt hg, ← mul_sum]
    exact mul_le_mul_of_nonneg_left en hg
  rw [eL, eR] at key
  refine key.trans (add_le_add (Real.sqrt_le_sqrt ?_) e2)
  linarith
/-- A call at a cell that no layer has read is a fresh draw. -/
theorem call_flat (A : DB C V → Prop) (A' : V → DB C V → Prop) (Rc : DB C V) (j : C) (U : ℕ) (ε : ℝ) (hj : Rc j = none)
    (hε : 0 ≤ ε) (hE : ∀ E : DB C V, E j = none → Rc.Within E → Loose Rc E U →
      A E ∨ (chance {u | A' u (E.put j u)} : ℝ) ≤ ε)
    (Ψ : St B C V) (hA : Agrees Rc Ψ) (hT : Thin Rc U Ψ) (h0 : ∑ b, rough j (Ψ b) = 0) :
    ∑ v, pot (ind (A' v)) (Rc.put j v) (cut j v Ψ) ≤ pot (ind A) Rc Ψ + ε * nrm Ψ := by
  have hθ : angle Rc j = Real.pi / 2 := by simp [angle, hj]
  have nn : ∀ b (E : DB C V), (0 : ℝ) ≤ if E j = none then ∑ u, ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 else 0 :=
    fun b E => by split_ifs <;> positivity
  have none_held : ∀ b (E : DB C V), E j = none → ∀ u, comp (angle Rc) (Ψ b) (E.put j u) = 0 := by
    intro b E h u
    have s0 : ∑ b, ∑ E : DB C V, (if E j = none then ∑ u, ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 else 0) ≤ 0 :=
      (sum_le_sum fun b _ => held_le (angle Rc) (Ψ b) j hθ).trans h0.le
    have s1 := (single_le_sum (fun E _ => nn b E) (mem_univ E)).trans
      ((single_le_sum (fun b _ => sum_nonneg fun E _ => nn b E) (mem_univ b)).trans s0)
    rw [if_pos h] at s1
    have s2 := (single_le_sum (f := fun u => ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2) (fun u _ => sq_nonneg _)
      (mem_univ u)).trans s1
    simpa using le_antisymm s2 (sq_nonneg _)
  have en := empty_le Rc j Ψ
  rw [Fintype.sum_prod_type] at en
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left en hε))
  rw [pot_after, pot_before _ _ j, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun E _ => ?_
  by_cases h : E j = none
  · simp only [h, if_true, none_held b E h, ind]
    by_cases hz : ∀ u, turned Rc j Ψ b E u = 0
    · simp [hz, comp_empty Rc j hj Ψ b E h]
    · obtain ⟨u0, hu0⟩ := not_forall.mp hz
      obtain ⟨hW, hL⟩ := rest_ok Rc j hj U Ψ hA hT b E h u0 hu0
      simpa using slice_flat (turned Rc j Ψ b E) (A E) (fun u => A' u (E.put j u)) ε hε (hE E h hW hL) _
        (comp_empty Rc j hj Ψ b E h) fun u => (comp_held Rc j hj Ψ b E u).symm.trans (none_held b E h u)
  · simp [h]
end Common.Walk
