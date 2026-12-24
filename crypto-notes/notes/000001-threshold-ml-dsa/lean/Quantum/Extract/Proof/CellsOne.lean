import Quantum.Extract.Proof.CellsSlot
/-! # The bounds on one cell -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C Y : Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
set_option linter.unusedSectionVars false

theorem keeps_one {ι : Type} {i j : DecidableEq ι} {M : Matrix ι ι ℂ}
    (h : M = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one _ _ i _ _))) :
    M = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one _ _ j _ _)) := by convert h
theorem share_eq (P : Y → Prop) : share P = (∑ y, if P y then (1 : ℝ) else 0) / Fintype.card Y := by
  unfold share Textbook.pr
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Finset.sum_boole]
  congr 2
  convert Fintype.card_subtype P
  exact Iff.rfl
theorem share_nonneg (P : Y → Prop) : 0 ≤ share P := ENNReal.toReal_nonneg
theorem card_pos' : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
/-- The inner product with the vector (empty) - (uniform). -/
def gap (a : Option Y → ℂ) : ℂ := a none - (∑ y, a (some y)) / (√(Fintype.card Y) : ℝ)
theorem swap_none (a : Option Y → ℂ) : ∑ u, swap none u * a u - a none = -gap a := by
  simp only [Fintype.sum_option, swap, gap, zero_mul, zero_add, ← Finset.mul_sum]; ring
theorem swap_some (a : Option Y → ℂ) (y : Y) : ∑ u, swap (some y) u * a u - a (some y) = gap a / (√(Fintype.card Y) : ℝ) := by
  have hr := root_mul (Y := Y); have hn := root_ne (Y := Y)
  simp only [Fintype.sum_option, swap, gap, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.mul_sum]
  rw [← hr]; field_simp; ring
theorem norm_div_root (w : ℂ) : ‖w / (√(Fintype.card Y) : ℝ)‖ ^ 2 = ‖w‖ ^ 2 / Fintype.card Y := by
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
theorem sum_sq_le (P : Y → Prop) (a : Y → ℂ) (h : ∀ y, ¬ P y → a y = 0) :
    ‖(∑ y, a y) / (√(Fintype.card Y) : ℝ)‖ ^ 2 ≤ share P * ∑ y, ‖a y‖ ^ 2 := by
  rw [norm_div_root, share_eq, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ card_pos'.le
  calc ‖∑ y, a y‖ ^ 2 ≤ (∑ y, (if P y then (1 : ℝ) else 0) * ‖a y‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))) 2
        by_cases e : P y <;> simp [e, h]
    _ ≤ (∑ y, (if P y then (1 : ℝ) else 0) ^ 2) * ∑ y, ‖a y‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by congr 1; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
theorem share_true : share (fun _ : Y => True) = 1 := by rw [share_eq]; simp
theorem gap_le (a : Option Y → ℂ) : ‖gap a‖ ^ 2 ≤ 2 * ∑ u, ‖a u‖ ^ 2 := by
  have h := sum_sq_le (fun _ => True) (fun y => a (some y)) fun _ h => (h trivial).elim
  rw [share_true, one_mul] at h
  have t := norm_sub_le (a none) ((∑ y, a (some y)) / (√(Fintype.card Y) : ℝ))
  rw [Fintype.sum_option]; unfold gap
  have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  nlinarith [sq_nonneg (‖a none‖ - ‖(∑ y, a (some y)) / ((√(Fintype.card Y) : ℝ) : ℂ)‖)]

/-! ## Sums by blocks -/
theorem sum_blocks (c : C) (h : (regs S C Y).Basis → ℝ) :
    ∑ z, h z = ∑ z, if db z c = none then ∑ u, h (put z c u) else 0 := by
  have e (u : Option Y) : (∑ z, if db z c = u then h z else 0) = ∑ z, if db z c = none then h (put z c u) else 0 := by
    let j : (regs S C Y).Basis → (regs S C Y).Basis := fun z => put z c (Equiv.swap none u (db z c))
    have inv : Involutive j := fun z => by simp [j]
    rw [← Equiv.sum_comp inv.toPerm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Involutive.coe_toPerm, j, db_put, update_self]
    by_cases k : db z c = none
    · simp [k]
    · rw [if_neg k, if_neg]; intro k'
      exact k ((Equiv.swap none u).injective (k'.trans (Equiv.swap_apply_left _ _).symm))
  calc ∑ z, h z = ∑ z, ∑ u, if db z c = u then h z else 0 := by simp
    _ = ∑ u, ∑ z, if db z c = none then h (put z c u) else 0 := by rw [Finset.sum_comm]; simp only [e]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
theorem le_of_blocks (c : C) {h h' : (regs S C Y).Basis → ℝ}
    (H : ∀ z, db z c = none → ∑ u, h (put z c u) ≤ ∑ u, h' (put z c u)) : ∑ z, h z ≤ ∑ z, h' z := by
  rw [sum_blocks c h, sum_blocks c h']
  exact Finset.sum_le_sum fun z _ => by split_ifs with k; exacts [H z k, le_rfl]

/-- The set P holds no database that is empty at c, and a share μ at most of the values at c. -/
def Small (c : C) (P : DB C Y → Prop) (μ : ℝ) : Prop :=
  ∀ D : DB C Y, D c = none → ¬ P D ∧ share (fun y => P (update D c (some y))) ≤ μ
variable {c : C} {P : DB C Y → Prop} {μ : ℝ} (L : Finset C) (φ : (regs S C Y).Basis → ℂ)
theorem Small.nonneg (h : Small c P μ) : 0 ≤ μ := (share_nonneg _).trans (h (fun _ => none) rfl).2
theorem G_of_mem (h : c ∈ L) : G S Y L c *ᵥ φ = φ := by rw [G, gate, if_pos h, cell_one, onDB_one, one_mulVec]
theorem G_put (h : c ∉ L) (z : (regs S C Y).Basis) (u : Option Y) :
    (G S Y L c *ᵥ φ) (put z c u) = ∑ v, swap u v * φ (put z c v) := by
  rw [G, gate, if_neg h, cell_mulVec]; simp
theorem mass_G : mass (G S Y L c *ᵥ φ) = mass φ := mass_keeps (S := regs S C Y) (keeps_one (gate_keeps L c)) φ
/-- The projection after the gate less the identity. -/
theorem left_le (h : Small c P μ) : mass (onDB (part P) *ᵥ (G S Y L c *ᵥ φ - φ)) ≤ 2 * μ * mass φ := by
  by_cases k : c ∈ L
  · rw [G_of_mem L φ k, sub_self, mulVec_zero, mass_zero]; exact mul_nonneg (by linarith [h.nonneg]) (mass_nonneg _)
  unfold mass; rw [Finset.mul_sum]
  refine le_of_blocks c fun z hz => ?_
  have e : update (db z) c none = db z := by rw [← hz, update_eq_self]
  simp only [part_mulVec, Pi.sub_apply, G_put L φ k, db_put, Fintype.sum_option (f := fun u => ‖ite _ _ _‖ ^ 2), e,
    if_neg (h _ hz).1, swap_some fun u => φ (put z c u)]
  have g := gap_le fun u => φ (put z c u)
  rw [← Finset.mul_sum]
  calc _ = share (fun y => P (update (db z) c (some y))) * ‖gap fun u => φ (put z c u)‖ ^ 2 := by
        rw [share_eq, norm_zero, zero_pow two_ne_zero, zero_add, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp only [norm_div_root, one_mul, zero_mul, norm_zero, zero_div, zero_pow two_ne_zero]
    _ ≤ μ * (2 * ∑ u, ‖φ (put z c u)‖ ^ 2) := mul_le_mul (h _ hz).2 g (sq_nonneg _) h.nonneg
    _ = _ := by ring
/-- The gate less the identity on a vector inside the set. -/
theorem right_le (h : Small c P μ) (hφ : ∀ z, ¬ P (db z) → φ z = 0) : mass (G S Y L c *ᵥ φ - φ) ≤ 2 * μ * mass φ := by
  by_cases k : c ∈ L
  · rw [G_of_mem L φ k, sub_self, mass_zero]; exact mul_nonneg (by linarith [h.nonneg]) (mass_nonneg _)
  unfold mass; rw [Finset.mul_sum]
  refine le_of_blocks c fun z hz => ?_
  have e : update (db z) c none = db z := by rw [← hz, update_eq_self]
  have z0 : φ (put z c none) = 0 := hφ _ (by rw [db_put, e]; exact (h _ hz).1)
  have g := sum_sq_le (fun y => P (update (db z) c (some y))) (fun y => φ (put z c (some y))) fun y hy => hφ _ hy
  have g' : ‖gap fun u => φ (put z c u)‖ ^ 2 ≤ μ * ∑ u, ‖φ (put z c u)‖ ^ 2 := by
    rw [gap, z0, zero_sub, norm_neg, Fintype.sum_option, z0, norm_zero, zero_pow two_ne_zero, zero_add]
    exact g.trans (mul_le_mul_of_nonneg_right (h _ hz).2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [← Finset.mul_sum, Fintype.sum_option]
  simp only [Pi.sub_apply, G_put L φ k, swap_some fun u => φ (put z c u), swap_none fun u => φ (put z c u), norm_neg,
    norm_div_root, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ card_pos'.ne']
  linarith
/-- The matrix that measures the cell c of a table. -/
abbrev J (S : Regs) (c : C) (v : Y ⊕ Y) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ := onDB (cell c (settled v))
theorem J_inl (y : Y) (z : (regs S C Y).Basis) : (J S c (.inl y) *ᵥ φ) z = if db z c = some y then φ z else 0 := by
  rw [J, cell_mulVec, Finset.sum_eq_single (some y)]
  · by_cases k : db z c = some y
    · rw [if_pos k, ← k, put_self]; simp [settled, k]
    · simp [settled, k]
  · intro u _ hu; simp [settled, hu]
  · simp
theorem J_inr (y : Y) (z : (regs S C Y).Basis) :
    (J S c (.inr y) *ᵥ φ) z = if db z c = some y then φ (put z c none) / (√(Fintype.card Y) : ℝ) else 0 := by
  rw [J, cell_mulVec, Finset.sum_eq_single none]
  · by_cases k : db z c = some y
    · simp [settled, k, div_eq_inv_mul]
    · simp [settled, k]
  · intro u _ hu; simp [settled, hu]
  · simp
theorem mass_J : ∑ v, mass (J S c v *ᵥ φ) = mass φ := sum_mass_op (S := regs S C Y) (keeps_one (settle_keeps c)) φ
/-- A uniform value for an empty cell meets the set with share μ. -/
theorem fill_le (h : Small c P μ) : ∑ y, mass (onDB (part P) *ᵥ (J S c (.inr y) *ᵥ φ)) ≤ μ * mass φ := by
  unfold mass; rw [Finset.mul_sum, Finset.sum_comm]
  refine le_of_blocks c fun z hz => ?_
  rw [← Finset.mul_sum, Fintype.sum_option]
  simp only [part_mulVec, J_inr, db_put, update_self, put_put, reduceCtorEq, if_false, ite_self, norm_zero,
    zero_pow two_ne_zero, Finset.sum_const_zero, zero_add, Option.some.injEq]
  calc _ = share (fun y => P (update (db z) c (some y))) * ‖φ (put z c none)‖ ^ 2 := by
        rw [share_eq, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single y]
        · split_ifs <;> simp_all only [norm_div_root, one_mul, zero_mul, norm_zero, zero_div, zero_pow two_ne_zero, not_true]
        · intro y' _ k; simp [k.symm]
        · simp
    _ ≤ μ * ∑ u, ‖φ (put z c u)‖ ^ 2 := mul_le_mul (h _ hz).2
        (Finset.single_le_sum (f := fun u => ‖φ (put z c u)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ none))
        (sq_nonneg _) h.nonneg
theorem read_le (P : DB C Y → Prop) : ∑ y, mass (onDB (part P) *ᵥ (J S c (.inl y) *ᵥ φ)) ≤ mass (onDB (part P) *ᵥ φ) := by
  refine le_trans (le_of_eq (b := ∑ y, mass (J S c (.inl y) *ᵥ (onDB (part P) *ᵥ φ))) ?_)
    (le_trans ?_ (mass_J (c := c) (onDB (part P) *ᵥ φ)).le)
  · refine Finset.sum_congr rfl fun y _ => congrArg mass (funext fun z => ?_)
    simp only [part_mulVec, J_inl]; split_ifs <;> rfl
  · rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mass_nonneg _)
/-- A projection that does not read the cell c commutes with each matrix on that cell. -/
theorem part_cell {A : DB C Y → Prop} (hA : ∀ D u, A (update D c u) ↔ A D) (F : Matrix (Option Y) (Option Y) ℂ) :
    onDB (cell c F) *ᵥ (onDB (part A) *ᵥ φ) = onDB (part A) *ᵥ (onDB (cell c F) *ᵥ φ) := funext fun z => by
  simp only [cell_mulVec, part_mulVec, db_put, hA]; split_ifs <;> simp
end Quantum.Extract
