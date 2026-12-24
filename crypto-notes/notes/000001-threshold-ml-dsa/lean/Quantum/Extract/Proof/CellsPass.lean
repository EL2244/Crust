import Quantum.Extract.Proof.CellsEnter
/-! # A query almost commutes with the measurement of a label that rarely reads the cell -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C T Q Y Γ ι : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Fintype Γ]
set_option linter.unusedSectionVars false
variable (lab : DB C Y → Γ) {μ : ℝ} (L : Finset C) (c : C) (φ : (regs S C Y).Basis → ℂ)

theorem stack_sub [Fintype ι] {S : Regs} (a b : ι → S.Basis → ℂ) :
    √(∑ i, mass (a i - b i)) ≤ √(∑ i, mass (a i)) + √(∑ i, mass (b i)) := by
  simpa [sub_eq_add_neg] using sqrt_sum_mass_add_le Finset.univ a fun i => -b i
/-- The projection on a value of the label. -/
abbrev A (S : Regs) (g : Γ) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ := onDB (part (lab · = g))
/-- The same, with the cell c read as empty. -/
abbrev A₀ (S : Regs) (g : Γ) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ := onDB (part fun D => lab (update D c none) = g)
def W (S : Regs) (g : Γ) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ := A lab S g - A₀ lab c S g
theorem A_eq (g : Γ) : A lab S g *ᵥ φ = W lab c S g *ᵥ φ + A₀ lab c S g *ᵥ φ := by rw [W, sub_mulVec, sub_add_cancel]
theorem W_apply (g : Γ) (z : (regs S C Y).Basis) :
    (W lab c S g *ᵥ φ) z = (if lab (db z) = g then φ z else 0) - if lab (update (db z) c none) = g then φ z else 0 := by
  rw [W, sub_mulVec, Pi.sub_apply, part_mulVec, part_mulVec]
theorem A₀_cell (g : Γ) (F : Matrix (Option Y) (Option Y) ℂ) :
    onDB (cell c F) *ᵥ (A₀ lab c S g *ᵥ φ) = A₀ lab c S g *ᵥ (onDB (cell c F) *ᵥ φ) := part_cell φ (fun D u => by rw [update_idem]) F
theorem adds_part' (P : DB C Y → Prop) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) :
    adds l f *ᵥ (onDB (part P) *ᵥ φ) = onDB (part P) *ᵥ (adds l f *ᵥ φ) := by rw [mulVec_mulVec, adds_part, ← mulVec_mulVec]
theorem adds_W (g : Γ) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) :
    adds l f *ᵥ (W lab c S g *ᵥ φ) = W lab c S g *ᵥ (adds l f *ᵥ φ) := by
  simp only [W, sub_mulVec, mulVec_sub, adds_part']
/-- The label reads the cell c only inside the small set P. -/
def Inside (P : DB C Y → Prop) (μ : ℝ) : Prop := Small c P μ ∧ ∀ D, ¬ P D → lab D = lab (update D c none)
variable {lab}
theorem Reads.inside (h : Reads lab μ) : ∃ P, Inside lab c P μ := by
  obtain ⟨P, hP, h⟩ := h c
  refine ⟨fun D => ∃ y, D c = some y ∧ P y, fun D hD => ⟨by simp [hD], by simpa using hP⟩, fun D k => ?_⟩
  cases e : D c with
  | none => rw [← e, update_eq_self]
  | some y => rw [← h D y fun p => k ⟨y, e, p⟩, ← e, update_eq_self]
variable {c} {P : DB C Y → Prop} (h : Inside lab c P μ)
include h
theorem W_out (g : Γ) (z : (regs S C Y).Basis) (k : ¬ P (db z)) : (W lab c S g *ᵥ φ) z = 0 := by
  rw [W_apply, ← h.2 _ k, sub_self]
theorem W_le : ∑ g, mass (W lab c S g *ᵥ φ) ≤ 2 * mass (onDB (part P) *ᵥ φ) := by
  unfold mass; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases k : P (db z)
  · rw [part_mulVec, if_pos k]
    calc _ ≤ ∑ g, ((if lab (db z) = g then ‖φ z‖ ^ 2 else 0) + if lab (update (db z) c none) = g then ‖φ z‖ ^ 2 else 0) := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [W_apply]; split_ifs <;> simp
      _ = _ := by rw [Finset.sum_add_distrib]; simp [two_mul]
  · simp [W_out φ h _ z k]
theorem root_four : √(4 * μ) = 2 * √μ := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem GW_le : √(∑ g, mass (G S Y L c *ᵥ (W lab c S g *ᵥ φ) - W lab c S g *ᵥ φ)) ≤ 2 * √μ * √(mass φ) := by
  have hμ := h.1.nonneg
  rw [← root_four h]; refine root_le (by linarith) ?_
  refine (Finset.sum_le_sum fun g _ => right_le L _ h.1 (W_out φ h g)).trans ?_
  rw [← Finset.mul_sum]
  nlinarith [W_le φ h, mass_part_le φ P]
theorem WG_le : √(∑ g, mass (W lab c S g *ᵥ (G S Y L c *ᵥ φ - φ))) ≤ 2 * √μ * √(mass φ) := by
  have hμ := h.1.nonneg
  rw [← root_four h]; refine root_le (by linarith) ?_
  linarith [W_le (G S Y L c *ᵥ φ - φ) h, left_le L φ h.1]
theorem pass_cell (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) :
    √(∑ g, mass (G S Y L c *ᵥ (adds l f *ᵥ (G S Y L c *ᵥ (A lab S g *ᵥ φ))) -
      A lab S g *ᵥ (G S Y L c *ᵥ (adds l f *ᵥ (G S Y L c *ᵥ φ))))) ≤ 8 * √μ * √(mass φ) := by
  have e (g) : G S Y L c *ᵥ (adds l f *ᵥ (G S Y L c *ᵥ (A lab S g *ᵥ φ))) -
      A lab S g *ᵥ (G S Y L c *ᵥ (adds l f *ᵥ (G S Y L c *ᵥ φ))) =
      G S Y L c *ᵥ (adds l f *ᵥ (G S Y L c *ᵥ (W lab c S g *ᵥ φ) - W lab c S g *ᵥ φ)) +
      (G S Y L c *ᵥ (W lab c S g *ᵥ (adds l f *ᵥ φ)) - W lab c S g *ᵥ (adds l f *ᵥ φ)) -
      W lab c S g *ᵥ (G S Y L c *ᵥ (adds l f *ᵥ (G S Y L c *ᵥ φ)) - adds l f *ᵥ (G S Y L c *ᵥ φ)) -
      adds l f *ᵥ (W lab c S g *ᵥ (G S Y L c *ᵥ φ - φ)) := by
    simp only [A_eq lab c, mulVec_add, mulVec_sub, adds_W, A₀_cell, adds_part']; abel
  have a1 := GW_le L φ h
  have a2 := GW_le L (adds l f *ᵥ φ) h
  have a3 := WG_le L (adds l f *ᵥ (G S Y L c *ᵥ φ)) h
  have a4 := WG_le L φ h
  rw [mass_adds] at a2; rw [mass_adds, mass_G] at a3
  simp only [e]
  refine (stack_sub (S := regs S C Y) _ _).trans ((add_le_add ((stack_sub (S := regs S C Y) _ _).trans
    (add_le_add (sqrt_sum_mass_add_le (S := regs S C Y) _ _ _) le_rfl)) le_rfl).trans ?_)
  simp only [mass_G, mass_adds]; linarith
theorem JW_le : √(∑ g, ∑ v, mass (J S c v *ᵥ (W lab c S g *ᵥ φ) - W lab c S g *ᵥ (J S c v *ᵥ φ))) ≤ 2 * √μ * √(mass φ) := by
  have hμ := h.1.nonneg
  rw [← root_four h]; refine root_le (by linarith) ?_
  have e1 (g y) : J S c (.inl y) *ᵥ (W lab c S g *ᵥ φ) - W lab c S g *ᵥ (J S c (.inl y) *ᵥ φ) = 0 := funext fun z => by
    simp only [Pi.sub_apply, J_inl, W_apply, Pi.zero_apply]; split_ifs <;> simp
  have e2 (g y) : J S c (.inr y) *ᵥ (W lab c S g *ᵥ φ) = 0 := funext fun z => by
    rw [J_inr, W_out φ h g _ (h.1 _ (by simp)).1]; simp
  simp only [Fintype.sum_sum_type, e1, e2, mass_zero, Finset.sum_const_zero, zero_add, zero_sub, mass_neg]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun y _ => W_le _ h).trans ?_
  rw [← Finset.mul_sum]
  nlinarith [fill_le φ h.1, mass_nonneg (S := regs S C Y) φ]
theorem pass_look : √(∑ g, ∑ v, mass (look L c v *ᵥ (A lab S g *ᵥ φ) - A lab S g *ᵥ (look L c v *ᵥ φ))) ≤ 8 * √μ * √(mass φ) := by
  have e (g v) : look L c v *ᵥ (A lab S g *ᵥ φ) - A lab S g *ᵥ (look L c v *ᵥ φ) =
      J S c v *ᵥ (G S Y L c *ᵥ (W lab c S g *ᵥ φ) - W lab c S g *ᵥ φ) - J S c v *ᵥ (W lab c S g *ᵥ (G S Y L c *ᵥ φ - φ)) +
      (J S c v *ᵥ (W lab c S g *ᵥ (G S Y L c *ᵥ φ)) - W lab c S g *ᵥ (J S c v *ᵥ (G S Y L c *ᵥ φ))) := by
    simp only [look_eq, ← mulVec_mulVec, A_eq lab c, mulVec_add, mulVec_sub, A₀_cell]; abel
  have a1 := GW_le L φ h
  have a2 := WG_le L φ h
  have a3 := JW_le (G S Y L c *ᵥ φ) h
  rw [mass_G] at a3
  simp only [e]
  rw [← Fintype.sum_prod_type'] at a3 ⊢
  refine (sqrt_sum_mass_add_le (S := regs S C Y) _ _ _).trans ((add_le_add (stack_sub (S := regs S C Y) _ _) a3).trans ?_)
  simp only [Fintype.sum_prod_type, mass_J]
  have : 0 ≤ √μ * √(mass φ) := by positivity
  linarith
omit h
theorem pass_slot (h : ∀ c, ∃ P, Inside lab c P μ) (i : Fin S.K) (f : S.X → Code C T Y R S.V) :
    √(∑ g, mass (query L {i} f *ᵥ (A lab S g *ᵥ φ) - A lab S g *ᵥ (query L {i} f *ᵥ φ))) ≤ 8 * √μ * √(mass φ) := by
  rw [← Real.sqrt_sq (show 0 ≤ 8 * √μ by positivity)]
  refine root_le (sq_nonneg _) ?_
  rw [Finset.sum_congr rfl fun g _ => mass_at _, Finset.sum_comm, mass_at φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [at_sub, at_query, at_onDB]
  simp only [← at_onDB]
  rcases slot_cases L f x i with k | ⟨c, g, k⟩ <;> simp only [at_onDB _ x (part _), k] <;>
    simp only [← at_onDB _ x (part _), k]
  · simp only [sub_self, mass_zero, Finset.sum_const_zero]; exact mul_nonneg (sq_nonneg _) (mass_nonneg _)
  · obtain ⟨P, hP⟩ := h c
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (pass_cell L (at_ x φ) hP {i} fun _ => g) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mass_nonneg _), mul_pow _ (√(mass _)), Real.sq_sqrt (mass_nonneg _)] at this
    simpa only [at_onDB] using this
theorem pass_query (h : ∀ c, ∃ P, Inside lab c P μ) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) :
    √(∑ g, mass (query L l f *ᵥ (A lab S g *ᵥ φ) - A lab S g *ᵥ (query L l f *ᵥ φ))) ≤ l.card * (8 * √μ) * √(mass φ) := by
  induction l using Finset.induction_on with
  | empty => simp only [query_empty, sub_self, mass_zero]; simp
  | insert i l hi ih =>
    have e (g) : query L (insert i l) f *ᵥ (A lab S g *ᵥ φ) - A lab S g *ᵥ (query L (insert i l) f *ᵥ φ) =
        query L {i} f *ᵥ (query L l f *ᵥ (A lab S g *ᵥ φ) - A lab S g *ᵥ (query L l f *ᵥ φ)) +
        (query L {i} f *ᵥ (A lab S g *ᵥ (query L l f *ᵥ φ)) - A lab S g *ᵥ (query L {i} f *ᵥ (query L l f *ᵥ φ))) := by
      simp only [query_insert L l f _ hi, mulVec_sub]; abel
    have a := pass_slot L (query L l f *ᵥ φ) h i f
    rw [mass_query] at a
    simp only [e]
    refine (sqrt_sum_mass_add_le (S := regs S C Y) _ _ _).trans ?_
    simp only [mass_query]
    rw [Finset.card_insert_of_notMem hi]; push_cast; linarith
theorem pass : Pass := by
  intro C T Q Y Γ R S _ _ _ _ _ lab μ L φ h
  exact ⟨fun l f => pass_query L φ h.inside l f, fun c => (h.inside c).elim fun _ hP => pass_look L φ hP⟩
end Quantum.Extract
