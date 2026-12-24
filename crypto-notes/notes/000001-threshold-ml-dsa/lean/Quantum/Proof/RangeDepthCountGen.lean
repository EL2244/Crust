import Quantum.Proof.RangeDepthCountBase
/-! # The generators as sums over cells, and the difference of the two sides of GenNear -/
noncomputable section
namespace Quantum.Deep.Count
open Classical Finset Matrix Function
variable {B C Y U A V : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype V]

/-- One over the root of the number of values. -/
def tt (V : Type) [Fintype V] : ℝ := (√(Fintype.card V))⁻¹
/-- The part of a generator at the cell x. -/
def part (w : DB C V → ℂ) (D : DB C V) (x : C) : ℂ :=
  if D x = none then -(tt V * ∑ y, w (update D x (some y))) else tt V * w (update D x none)
theorem sum_off (D' : DB C V) (x : C) (F : DB C V → ℂ) :
    ∑ D, (if ∀ c, c ≠ x → D' c = D c then F D else 0) = ∑ o, F (update D' x o) := by
  rw [← sum_filter]
  refine (sum_bij (fun o _ => update D' x o) (fun o _ => mem_filter.2 ⟨mem_univ _, fun c hc => by simp [hc]⟩)
    (fun o _ o' _ e => by simpa using congrFun e x) (fun D hD => ⟨D x, mem_univ _, funext fun c => ?_⟩) fun _ _ => rfl).symm
  by_cases hc : c = x
  · subst hc; simp
  · simp [hc, (mem_filter.1 hD).2 c hc]
theorem gen_apply (T : Finset C) (D' : DB C V) (w : DB C V → ℂ) : ∑ D, gen T D' D * w D = ∑ x ∈ T, part w D' x := by
  simp only [gen, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_off D' x fun D => turn (D' x) (D x) * w D, Fintype.sum_option]
  unfold part tt
  cases h : D' x <;> simp [turn, mul_sum]
theorem genR_apply (T : B → Finset C) (v : Real B C Y U A → ℂ) (b : B) (D : DB C Y) (Γ : A → U) :
    (genR T *ᵥ v) (b, D, Γ) = ∑ x ∈ T b, part (fun D' => v (b, D', Γ)) D x := by
  rw [← gen_apply]
  simp only [mulVec, dotProduct, genR, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun D' _ => ?_
  rw [sum_comm]
  simp
theorem genI_apply (T : B → Finset C) (m : ℕ) (ω : Ideal B C Y U → ℂ) (hω : On (Good T m) ω) (b : B) (E : DB C (Y × U)) :
    (genI T m *ᵥ ω) (b, E) = if Good T m (b, E) then ∑ x ∈ T b, part (fun E' => ω (b, E')) E x else 0 := by
  rw [← gen_apply]
  simp only [mulVec, dotProduct, genI, Fintype.sum_prod_type]
  split_ifs with h
  · rw [sum_comm]
    refine sum_congr rfl fun E' _ => ?_
    rw [sum_eq_single b (fun b' _ hb => by simp [Ne.symm hb]) (by simp)]
    by_cases h0 : ω (b, E') = 0
    · simp [h0]
    · simp [h, hω _ h0]
  · simp [h]

variable {a : C → Y → A}
omit [Fintype C] [Fintype Y] [Fintype U] [Fintype A] in
theorem lift_update (D : DB C Y) (Γ : A → U) (x : C) (o : Option Y) :
    lift a (update D x o) Γ = update (lift a D Γ) x (o.map fun u => (u, Γ (a x u))) := by
  funext c; unfold lift
  by_cases hc : c = x
  · subst hc; simp
  · simp [hc]
omit [Fintype C] [Fintype Y] [Fintype U] [Fintype A] in
theorem lift_none (D : DB C Y) (Γ : A → U) (x : C) : lift a D Γ x = none ↔ D x = none := by simp [lift]
omit [Fintype V] in
theorem nfill_put {D : DB C V} {x : C} (h : D x = none) (y : V) : nfill (update D x (some y)) = nfill D + 1 := by
  unfold nfill
  rw [← card_insert_of_notMem (a := x) (by simp [h])]
  congr 1; ext c
  by_cases hc : c = x
  · subst hc; simp
  · simp [hc]
omit [Fintype Y] in
theorem wt_put {D : DB C Y} {x : C} (h : D x = none) (y : Y) :
    wt U A (update D x (some y)) = √(Fintype.card U) * wt U A D := by
  unfold wt; rw [nfill_put h, ← Real.sqrt_mul (Nat.cast_nonneg _), pow_succ]; congr 1; ring
omit [Fintype Y] in
theorem wt_drop {D : DB C Y} {x : C} (h : D x ≠ none) : wt U A D = √(Fintype.card U) * wt U A (update D x none) := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
  rw [← wt_put (x := x) (by simp) y, update_idem, ← hy, update_eq_self]
theorem tt_prod [Nonempty U] : tt (Y × U) * √(Fintype.card U) = tt Y := by
  have hU : (0 : ℝ) < √(Fintype.card U) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  unfold tt; rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_assoc,
    inv_mul_cancel₀ hU.ne', mul_one]
theorem tt_sq : tt V ^ 2 = (Fintype.card V : ℝ)⁻¹ := by unfold tt; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

omit [Fintype B] [Fintype Y] [Fintype U] in
/-- A cell of T that is filled in a database which is not good leaves it not good. -/
theorem good_of_put {T : B → Finset C} {m : ℕ} {b : B} {E : DB C (Y × U)} {x : C} (hx : x ∈ T b) (h : E x = none)
    {p : Y × U} (g : Good T m (b, update E x (some p))) : Good T m (b, E) := by
  refine ⟨fun z z' q q' hz hz' e => g.1 z z' q q' ?_ ?_ e, le_trans (le_of_eq ?_) g.2⟩
  · show update E x (some p) z = some q
    rwa [update_of_ne (by rintro rfl; exact absurd (h.symm.trans hz) nofun)]
  · show update E x (some p) z' = some q'
    rwa [update_of_ne (by rintro rfl; exact absurd (h.symm.trans hz') nofun)]
  · congr 1; ext c
    by_cases hc : c = x
    · subst hc; simp [hx]
    · simp [hc]

/-- The mean of g over the second part. -/
def mid (g : U → ℂ) : ℂ := (∑ u, g u) / Fintype.card U
variable (a)
/-- A removal from a database with two equal first parts. -/
def left (T : B → Finset C) (m : ℕ) (ω : Ideal B C Y U → ℂ) (b : B) (D : DB C Y) (Γ : A → U) (x : C) : ℂ :=
  if D x ≠ none ∧ ¬ Good T m (b, lift a D Γ) then tt Y * (wt U A (update D x none) * ω (b, lift a (update D x none) Γ)) else 0
/-- The part at one value y of an address that a removal leaves behind. -/
def bit (ω : Ideal B C Y U → ℂ) (b : B) (D : DB C Y) (x : C) (y : Y) (Γ : A → U) : ℂ :=
  ω (b, update (lift a D Γ) x (some (y, Γ (a x y)))) - mid fun u => ω (b, update (lift a D Γ) x (some (y, u)))
def right (ω : Ideal B C Y U → ℂ) (b : B) (D : DB C Y) (Γ : A → U) (x : C) : ℂ :=
  if D x = none then -(tt Y * (√(Fintype.card U) * wt U A D : ℝ) * ∑ y, bit a ω b D x y Γ) else 0
variable {a}
omit [Fintype B] in
theorem right_bad {T : B → Finset C} {m : ℕ} {ω : Ideal B C Y U → ℂ} (hω : On (Good T m) ω) {b D Γ x} (hx : x ∈ T b)
    (h : ¬ Good T m (b, lift a D Γ)) : right a ω b D Γ x = 0 := by
  unfold right
  split_ifs with h0
  · have (p : Y × U) : ω (b, update (lift a D Γ) x (some p)) = 0 := by
      by_contra e; exact h (good_of_put hx ((lift_none D Γ x).2 h0) (hω _ e))
    simp [bit, mid, this]
  · rfl
theorem diff_apply [Nonempty U] (T : B → Finset C) (m : ℕ) (ω : Ideal B C Y U → ℂ) (hω : On (Good T m) ω) (b D Γ) :
    (genR T *ᵥ (iota a *ᵥ ω)) (b, D, Γ) - (iota a *ᵥ (genI T m *ᵥ ω)) (b, D, Γ) =
      ∑ x ∈ T b, left a T m ω b D Γ x + ∑ x ∈ T b, right a ω b D Γ x := by
  have hU : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have sq : ((√(Fintype.card U) : ℝ) : ℂ) * (√(Fintype.card U) : ℝ) = Fintype.card U := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have tp : (tt Y : ℂ) = tt (Y × U) * (√(Fintype.card U) : ℝ) := by rw [← tt_prod (U := U)]; simp
  rw [genR_apply, iota_apply, genI_apply T m ω hω, ← sum_add_distrib]
  simp only [iota_apply]
  by_cases g : Good T m (b, lift a D Γ)
  · rw [if_pos g, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold part left right
    by_cases h : D x = none
    · simp only [h, (lift_none D Γ x).2 h, if_true, ne_eq, not_true, false_and, if_false, zero_add, wt_put h, lift_update,
        Option.map_some, bit, mid, sum_sub_distrib, Fintype.sum_prod_type, ← sum_div, ← mul_sum, tp]
      push_cast
      field_simp
      linear_combination -(tt (Y × U) * wt U A D * ∑ y, ∑ u, ω (b, update (lift a D Γ) x (some (y, u)))) * sq
    · simp only [h, mt (lift_none D Γ x).1 h, g, if_false, not_true, and_false, add_zero, lift_update, Option.map_none,
        wt_drop (U := U) (A := A) h, tp]
      push_cast; ring
  · rw [if_neg g, mul_zero, sub_zero]
    refine sum_congr rfl fun x hx => ?_
    rw [right_bad hω hx g, add_zero]
    unfold part left
    by_cases h : D x = none
    · have (y : Y) : ω (b, lift a (update D x (some y)) Γ) = 0 := by
        by_contra e; rw [lift_update] at e; exact g (good_of_put hx ((lift_none D Γ x).2 h) (hω _ e))
      simp [h, this]
    · simp [h, g]
end Quantum.Deep.Count
