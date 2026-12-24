import Quantum.Extract.Proof.PointsTop
import Quantum.Extract.Proof.CellsPass
import Quantum.Extract.Proof.InductionGentle
/-! # Reading one cell ahead, and the weight on empty cells of the table

rd L c u uncompresses the cell c and projects it on u. It commutes with queries, and almost with extraction. void sums
the weight on which a cell of the table is empty. Only extraction raises it. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function Textbook Reset Induct
variable {C T Q Y α σ : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
variable (L : Finset C) (c : C) (φ : (regs S C Y).Basis → ℂ)

theorem turn_left : turn (Y := Y) (insert c L) = cell c (gate L c) * turn L := by
  rw [turn_eq, turn_eq, cell, tensor_mul]; congr 1; funext y
  by_cases e : y = c
  · subst e; rw [update_self, gate_mul, gate, if_pos (Finset.mem_insert_self _ _)]
  · simp [gate, e]
theorem turn_right : turn (Y := Y) (insert c L) = turn L * cell c (gate L c) := by
  rw [turn_eq, turn_eq, cell, tensor_mul]; congr 1; funext y
  by_cases e : y = c
  · subst e; rw [update_self, gate_mul, gate, if_pos (Finset.mem_insert_self _ _)]
  · simp [gate, e]
theorem G_G : G S Y L c *ᵥ (G S Y L c *ᵥ φ) = φ := by rw [mulVec_mulVec, onDB_mul, cell_mul, gate_mul, cell_one, onDB_one, one_mulVec]
theorem turn_G : onDB (turn (insert c L)) *ᵥ (G S Y L c *ᵥ φ) = onDB (turn L) *ᵥ φ := by
  rw [turn_right, ← onDB_mul, ← mulVec_mulVec, G_G]
theorem G_turn : G S Y L c *ᵥ (onDB (turn L) *ᵥ φ) = onDB (turn (insert c L)) *ᵥ φ := by rw [turn_left, ← onDB_mul, ← mulVec_mulVec]
theorem pj_turn {L : Finset C} {c : C} (hc : c ∈ L) (u : Option Y) (φ : (regs S C Y).Basis → ℂ) :
    pj (· c = u) (onDB (turn L) *ᵥ φ) = onDB (turn L) *ᵥ pj (· c = u) φ := funext fun z => by
  rw [pj_apply, onDB_mulVec, onDB_mulVec]
  simp only [pj_apply, db_mk]
  have k (D : DB C Y) (h : db z c ≠ D c) : turn L (db z) D = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ c) (by rw [if_pos hc, if_neg h])
  split_ifs with a
  · refine Finset.sum_congr rfl fun D _ => ?_
    by_cases b : D c = u
    · exact congrArg _ (if_pos b).symm
    · rw [k D fun e => b (e ▸ a), zero_mul, zero_mul]
  · refine (Finset.sum_eq_zero fun D _ => ?_).symm
    by_cases b : D c = u
    · rw [k D fun e => a (e ▸ b), zero_mul]
    · exact (congrArg _ (if_neg b)).trans (mul_zero _)
theorem mass_turn : mass (onDB (turn L) *ᵥ φ) = mass φ :=
  mass_keeps (S := regs S C Y) (by rw [onDB_conj, turn_conj, onDB_mul, turn_mul, onDB_one]; exact one_eq _ _) φ
theorem pj_adds (P : DB C Y → Prop) (l) (f : S.X → Code C T Y R S.V) : pj P (adds l f *ᵥ φ) = adds l f *ᵥ pj P φ :=
  (adds_part' φ P l f).symm
def rd (u : Option Y) : (regs S C Y).Basis → ℂ := pj (· c = u) (G S Y L c *ᵥ φ)
theorem sum_rd : ∑ u, mass (rd L c φ u) = mass φ := (sum_mass_pj (fun D : DB C Y => D c) _).trans (mass_G L φ)
theorem rd_query (u) (l) (f : S.X → Code C T Y R S.V) : query (insert c L) l f *ᵥ rd L c φ u = rd L c (query L l f *ᵥ φ) u := by
  have m := Finset.mem_insert_self c L
  rw [rd, rd, query_mulVec, query_mulVec, ← pj_turn m, turn_G, G_turn, pj_turn m, pj_adds]
theorem rd_onOwn (u) (M) : onOwn M *ᵥ rd L c φ u = rd L c (onOwn M *ᵥ φ) u := by
  rw [rd, rd, ← pj_onOwn, mulVec_mulVec, ← onDB_onOwn, ← mulVec_mulVec]
theorem rd_shift (u) (l v) : shift (S := regs S C Y) l v (rd L c φ u) = rd L c (shift (S := regs S C Y) l v φ) u := by
  rw [rd, rd, ← pj_shift]; exact congrArg _ (shift_onDB (S := S) _ φ l v)
theorem cell_comm {c c' : C} (h : c' ≠ c) (F F' : Matrix (Option Y) (Option Y) ℂ) :
    onDB (cell c F) *ᵥ (onDB (cell c' F') *ᵥ φ) = onDB (cell c' F') *ᵥ (onDB (cell c F) *ᵥ φ) := by
  rw [mulVec_mulVec, mulVec_mulVec, onDB_mul, onDB_mul, cell, cell, tensor_mul, tensor_mul]
  congr 3; funext y
  by_cases e : y = c
  · subst e; simp [update_of_ne h.symm]
  · simp [update_of_ne e]
theorem pj_cell {c c' : C} (h : c' ≠ c) (u) (F : Matrix (Option Y) (Option Y) ℂ) :
    pj (· c = u) (onDB (cell c' F) *ᵥ φ) = onDB (cell c' F) *ᵥ pj (· c = u) φ :=
  (part_cell φ (fun D v => by rw [update_of_ne h.symm]) F).symm
theorem rd_look {c c' : C} (h : c' ≠ c) (u v) : look (insert c L) c' v *ᵥ rd L c φ u = rd (insert c' L) c (look L c' v *ᵥ φ) u := by
  have g1 : gate (Y := Y) (insert c L) c' = gate L c' := by simp [gate, h]
  have g2 : gate (Y := Y) (insert c' L) c = gate L c := by simp [gate, h.symm]
  rw [rd, rd, look_eq, look_eq, ← mulVec_mulVec, ← mulVec_mulVec, g1, G, G, g2, cell_comm _ h, cell_comm _ h, pj_cell _ h, pj_cell _ h]
variable {mark : C → Y → T} {γ : ℝ}
theorem first_inside (rare : Rare mark γ) (τ : T) : Inside (first mark τ) c (first mark τ · = some c) γ := by
  refine ⟨fun D hD => ⟨fun e => by obtain ⟨y, a, -⟩ := first_spec e; simp [hD] at a, (Extract.share_mono fun y e => ?_).trans (rare.2 c τ)⟩,
    fun D k => ?_⟩
  · obtain ⟨y', a, b⟩ := first_spec e
    obtain rfl : y = y' := by simpa using a
    exact b
  · have e : (Finset.univ.filter fun c' => ∃ y, update D c none c' = some y ∧ mark c' y = τ) =
        (Finset.univ.filter fun c' => ∃ y, D c' = some y ∧ mark c' y = τ).erase c := by
      ext c'; by_cases x : c' = c <;> simp [x, update_of_ne]
    replace k : ¬ first mark τ D = some c := k
    unfold first at k ⊢
    rw [e]
    generalize (Finset.univ.filter fun c' => ∃ y, D c' = some y ∧ mark c' y = τ) = s at k ⊢
    change s.min = (s.erase c).min
    refine le_antisymm (Finset.min_mono (Finset.erase_subset _ _)) ?_
    cases m : s.min with
    | top => exact le_top
    | coe a => exact Finset.min_le (Finset.mem_erase.2 ⟨fun x => k (x ▸ m), Finset.mem_of_min m⟩)
/-- The commutator of the gate and an extraction. -/
theorem rd_extract (rare : Rare mark γ) (τ : T) : √(∑ v, ∑ u, mass (pj (first mark τ · = v) (rd L c φ u) -
    rd L c (pj (first mark τ · = v) φ) u)) ≤ 4 * √γ * √(mass φ) := by
  have h := first_inside c rare τ
  have e (v u) : pj (first mark τ · = v) (rd L c φ u) - rd L c (pj (first mark τ · = v) φ) u = pj (· c = u)
      (W (first mark τ) c S v *ᵥ (G S Y L c *ᵥ φ - φ) - (G S Y L c *ᵥ (W (first mark τ) c S v *ᵥ φ) - W (first mark τ) c S v *ᵥ φ)) := by
    have c1 (ξ : (regs S C Y).Basis → ℂ) : pj (first mark τ · = v) (pj (· c = u) ξ) = pj (· c = u) (pj (first mark τ · = v) ξ) :=
      funext fun z => by simp only [pj_apply]; split_ifs <;> rfl
    rw [rd, rd, c1, ← pj_sub]
    congr 1
    rw [pj, pj, A_eq (first mark τ) c (G S Y L c *ᵥ φ), A_eq (first mark τ) c φ, mulVec_add, A₀_cell, mulVec_sub]; abel
  simp only [e, sum_mass_pj fun D : DB C Y => D c]
  linarith [stack_sub (S := regs S C Y) (fun v => W (first mark τ) c S v *ᵥ (G S Y L c *ᵥ φ - φ))
    fun v => G S Y L c *ᵥ (W (first mark τ) c S v *ᵥ φ) - W (first mark τ) c S v *ᵥ φ, GW_le L φ h, WG_le L φ h]

/-! ## Empty cells of the table -/
def void : ℝ := ∑ c, mass (rd L c φ none)
theorem void_nonneg : 0 ≤ void L φ := Finset.sum_nonneg fun _ _ => mass_nonneg _
theorem mass_rd (u) : mass (rd L c φ u) = mass (pj (· c = u) (onDB (turn L) *ᵥ φ)) := by
  rw [← turn_G, pj_turn (Finset.mem_insert_self c L), mass_turn, rd]
theorem void_empty (ψ : S.Basis → ℂ) : void (∅ : Finset C) (empty (Y := Y) ψ) = 0 := Finset.sum_eq_zero fun c _ => by
  rw [mass_rd, empty_eq, Extract.turn_turn, pj, part_zero fun z hz => tab_other _ fun H e => by simp [e, full] at hz, mass_zero]
theorem void_query (l) (f : S.X → Code C T Y R S.V) : void L (query L l f *ᵥ φ) = void L φ :=
  Finset.sum_congr rfl fun c _ => by rw [← rd_query, mass_query]
theorem void_shift (l v) : void L (shift (S := regs S C Y) l v φ) = void L φ :=
  Finset.sum_congr rfl fun c _ => by rw [← rd_shift, mass_shift]
theorem void_onOwn {m} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) :
    ∑ i, void L (onOwn (op i) *ᵥ φ) = void L φ := by
  unfold void; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp only [← rd_onOwn, sum_mass_onOwn h]
theorem void_look : ∑ v, void (insert c L) (look L c v *ᵥ φ) ≤ void L φ := by
  unfold void; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c' _ => ?_
  by_cases h : c = c'
  · subst h
    refine (Finset.sum_eq_zero fun v _ => ?_).trans_le (mass_nonneg _)
    rw [rd, G_of_mem _ _ (Finset.mem_insert_self c L), look_eq, ← mulVec_mulVec, pj, part_zero fun z hz => ?_, mass_zero]
    cases v with
    | inl y => rw [J_inl, if_neg (by simp [hz])]
    | inr y => rw [J_inr, if_neg (by simp [hz])]
  · simp only [← rd_look L φ h, sum_mass_look, le_refl]
theorem void_extract (rare : Rare mark γ) (τ : T) :
    √(∑ v, void L (pj (first mark τ · = v) φ)) ≤ √(void L φ) + 2 * √γ * √(mass φ) := by
  have e (c v) : rd L c (pj (first mark τ · = v) φ) none = A₀ (first mark τ) c S v *ᵥ rd L c φ none +
      pj (· c = none) (G S Y L c *ᵥ (W (first mark τ) c S v *ᵥ φ) - W (first mark τ) c S v *ᵥ φ) := by
    have z : pj (· c = none) (W (first mark τ) c S v *ᵥ φ) = 0 :=
      part_zero fun z hz => W_out φ (first_inside c rare τ) v z ((first_inside c rare τ).1 _ hz).1
    have c1 (ξ : (regs S C Y).Basis → ℂ) : pj (· c = none) (A₀ (first mark τ) c S v *ᵥ ξ) = A₀ (first mark τ) c S v *ᵥ pj (· c = none) ξ :=
      funext fun z => by simp only [pj_apply, part_mulVec]; split_ifs <;> rfl
    rw [rd, rd, pj_sub, z, sub_zero, pj.eq_1 (first mark τ · = v), A_eq (first mark τ) c φ, mulVec_add, A₀_cell, pj_add, c1, add_comm]
  have m := sqrt_sum_mass_add_le (S := regs S C Y) Finset.univ (fun p : C × Option C => A₀ (first mark τ) p.1 S p.2 *ᵥ rd L p.1 φ none)
    fun p => pj (· p.1 = none) (G S Y L p.1 *ᵥ (W (first mark τ) p.1 S p.2 *ᵥ φ) - W (first mark τ) p.1 S p.2 *ᵥ φ)
  simp only [Fintype.sum_prod_type, ← e] at m
  unfold void; rw [Finset.sum_comm]
  refine m.trans (add_le_add (le_of_eq (congrArg _ (Finset.sum_congr rfl fun c _ =>
    sum_mass_pj (fun D => first mark τ (update D c none)) _))) ?_)
  have four : √(4 * γ) = 2 * √γ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hγ := rare.1
  rw [← four]; refine root_le (by linarith) ?_
  have one (c : C) : ∑ v, mass (pj (· c = none) (G S Y L c *ᵥ (W (first mark τ) c S v *ᵥ φ) - W (first mark τ) c S v *ᵥ φ)) ≤
      4 * γ * mass (pj (first mark τ · = some c) φ) := by
    have h := first_inside c rare τ
    refine (Finset.sum_le_sum fun v _ => (mass_part_le _ _).trans (right_le L _ h.1 (W_out φ h v))).trans ?_
    rw [← Finset.mul_sum]
    have := W_le φ h
    unfold pj; nlinarith
  refine (Finset.sum_le_sum fun c _ => one c).trans ?_
  rw [← Finset.mul_sum, ← sum_mass_pj (first mark τ) φ, Fintype.sum_option]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mass_nonneg _)) (by linarith)
end Quantum.Extract
