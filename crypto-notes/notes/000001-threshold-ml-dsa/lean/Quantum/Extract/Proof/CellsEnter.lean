import Quantum.Extract.Proof.CellsOne
/-! # The weight that a query moves into a scarce set of databases -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C T Q Y : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
set_option linter.unusedSectionVars false
variable {B : DB C Y → Prop} {n m : ℕ} {μ : ℝ} {φ : (regs S C Y).Basis → ℂ} (L : Finset C)

theorem share_mono {P P' : Y → Prop} (h : ∀ y, P y → P' y) : share P ≤ share P' := by
  rw [share_eq, share_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) card_pos'.le
  by_cases e : P y
  · simp [e, h y e]
  · rw [if_neg e]; split_ifs <;> norm_num
theorem share_false {P : Y → Prop} (h : ∀ y, ¬ P y) : share P = 0 := by rw [share_eq]; simp [h]
theorem root_le {a b k : ℝ} (hk : 0 ≤ k) (h : a ≤ k * b) : √a ≤ √k * √b := by rw [← Real.sqrt_mul hk]; exact Real.sqrt_le_sqrt h
/-- The rest of the database is outside the set and small. -/
def Good (B : DB C Y → Prop) (n : ℕ) (E : DB C Y) : Prop := ¬ B E ∧ size E ≤ n
/-- The database lies in the set by its cell c. -/
def New (B : DB C Y → Prop) (n : ℕ) (c : C) (D : DB C Y) : Prop := B D ∧ Good B n (update D c none)
theorem Scarce.small (h : Scarce B n μ) (hμ : 0 ≤ μ) (c : C) : Small c (New B n c) μ := fun D hD => by
  have e : update D c none = D := by rw [← hD, update_eq_self]
  refine ⟨fun k => k.2.1 (e.symm ▸ k.1), ?_⟩
  by_cases g : Good B n D
  · exact (share_mono fun y k => k.1).trans ((h c D hD).2 g.1 g.2)
  · rw [share_false fun y k => g (by simpa [New, e] using k.2)]; exact hμ
theorem Scarce.rest (h : Scarce B n μ) (hφ : Within m φ) (hm : m ≤ n) (out : ∀ z, B (db z) → φ z = 0) (c : C) :
    Rest c (Good B n) φ := fun z hz => by
  refine ⟨fun k => hz (out z ?_), ((size_drop _ c).1.trans (hφ z hz)).trans hm⟩
  cases e : db z c with
  | none => rwa [← e, update_eq_self] at k
  | some y => have := (h c _ (update_self ..)).1 k y; rwa [update_idem, ← e, update_eq_self] at this
theorem Rest.part_eq {c : C} (h : Rest c (Good B n) φ) : onDB (part B) *ᵥ φ = onDB (part (New B n c)) *ᵥ φ := funext fun z => by
  simp only [part_mulVec]
  by_cases e : φ z = 0
  · simp [e]
  · exact if_congr ⟨fun k => ⟨k, h z e⟩, fun k => k.1⟩ rfl rfl
theorem part_zero {P : DB C Y → Prop} (out : ∀ z, P (db z) → φ z = 0) : onDB (part P) *ᵥ φ = 0 := funext fun z => by
  rw [part_mulVec]; split_ifs with k; exacts [out z k, rfl]
theorem part_split (P : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) :
    φ = onDB (part P) *ᵥ φ + onDB (part (¬ P ·)) *ᵥ φ := funext fun z => by
  simp only [Pi.add_apply, part_mulVec]; by_cases k : P (db z) <;> simp [k]
theorem enter_cell {P : DB C Y → Prop} {c : C} (h : Small c P μ) (out : ∀ z, P (db z) → φ z = 0) (l : Finset (Fin S.K))
    (f : S.X → Code C T Y R S.V) :
    √(mass (onDB (part P) *ᵥ (G S Y L c *ᵥ (adds l f *ᵥ (G S Y L c *ᵥ φ))))) ≤ 2 * √(2 * μ) * √(mass φ) := by
  have hμ : 0 ≤ 2 * μ := by linarith [h.nonneg]
  set χ := adds l f *ᵥ (G S Y L c *ᵥ φ) with hχ
  have e : onDB (part P) *ᵥ (G S Y L c *ᵥ χ) =
      onDB (part P) *ᵥ (G S Y L c *ᵥ χ - χ) + adds l f *ᵥ (onDB (part P) *ᵥ (G S Y L c *ᵥ φ - φ)) := by
    rw [mulVec_sub, mulVec_sub, part_zero out, sub_zero, mulVec_mulVec _ (adds l f), adds_part, ← mulVec_mulVec, sub_add_cancel]
  have a := root_le hμ (left_le L χ h)
  have b := root_le hμ (left_le L φ h)
  rw [hχ, mass_adds, mass_G, ← hχ] at a
  rw [e]
  refine (sqrt_mass_add_le (S := regs S C Y) _ _).trans ?_
  rw [mass_adds]; linarith
theorem enter_out (h : Scarce B n μ) (hμ : 0 ≤ μ) (hφ : Within m φ) (hm : m ≤ n) (out : ∀ z, B (db z) → φ z = 0) (i : Fin S.K)
    (f : S.X → Code C T Y R S.V) : mass (onDB (part B) *ᵥ (query L {i} f *ᵥ φ)) ≤ 8 * μ * mass φ := by
  rw [mass_at, mass_at φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have out' : ∀ z, B (db z) → at_ x φ z = 0 := fun z k => by simp [at_, out z k]
  rw [at_onDB, at_query]
  rcases slot_cases L f x i with k | ⟨c, g, k⟩ <;> rw [k]
  · rw [part_zero out', mass_zero]; exact mul_nonneg (by linarith) (mass_nonneg _)
  · have r := h.rest (hφ.at x) hm out' c
    rw [(((r.cell _).adds _ _).cell _).part_eq]
    have b := enter_cell L (h.small hμ c) (fun z k => out' z k.1) {i} fun _ => g
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
    rw [Real.sq_sqrt (mass_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (mass_nonneg _), Real.sq_sqrt (by linarith)] at this
    linarith
theorem root_eight (μ : ℝ) : √(8 * μ) = 2 * √(2 * μ) := by
  rw [show 8 * μ = 2 ^ 2 * (2 * μ) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem not_out (B : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) : ∀ z, B (db z) → (onDB (part (¬ B ·)) *ᵥ φ) z = 0 :=
  fun z k => by rw [part_mulVec, if_neg (not_not.2 k)]
theorem enter_slot (h : Scarce B n μ) (hμ : 0 ≤ μ) (hφ : Within m φ) (hm : m ≤ n) (i : Fin S.K) (f : S.X → Code C T Y R S.V) :
    √(mass (onDB (part B) *ᵥ (query L {i} f *ᵥ φ))) ≤ √(mass (onDB (part B) *ᵥ φ)) + 2 * √(2 * μ) * √(mass φ) := by
  have a := root_le (by linarith) (enter_out L h hμ (hφ.part (¬ B ·)) hm (not_out B φ) i f)
  have b := Real.sqrt_le_sqrt (mass_part_le φ (¬ B ·))
  have d := Real.sqrt_le_sqrt ((mass_part_le (query L {i} f *ᵥ (onDB (part B) *ᵥ φ)) B).trans (mass_query _ _ _ L).le)
  rw [root_eight] at a
  conv_lhs => rw [part_split B φ, mulVec_add, mulVec_add]
  refine (sqrt_mass_add_le (S := regs S C Y) _ _).trans (add_le_add d (a.trans ?_))
  exact mul_le_mul_of_nonneg_left b (by positivity)
theorem enter_query (h : Scarce B n μ) (hμ : 0 ≤ μ) (hφ : Within m φ) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V)
    (hm : m + l.card ≤ n) :
    √(mass (onDB (part B) *ᵥ (query L l f *ᵥ φ))) ≤ √(mass (onDB (part B) *ᵥ φ)) + l.card * (2 * √(2 * μ)) * √(mass φ) := by
  induction l using Finset.induction_on with
  | empty => rw [query_empty]; simp
  | insert i l hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hm ⊢
    have a := enter_slot L h hμ (hφ.query L l f) (by omega) i f
    rw [mass_query] at a
    rw [query_insert L l f φ hi]
    have := ih (by omega)
    push_cast; linarith
theorem enter_look (h : Scarce B n μ) (hμ : 0 ≤ μ) (hφ : Within m φ) (c : C) (hm : m ≤ n) :
    √(∑ v, mass (onDB (part B) *ᵥ (look L c v *ᵥ φ))) ≤ √(mass (onDB (part B) *ᵥ φ)) + 2 * √(2 * μ) * √(mass φ) := by
  set ψ := onDB (part (¬ B ·)) *ᵥ φ
  have r := h.rest (hφ.part (¬ B ·)) hm (not_out B φ) c
  have s := h.small hμ c
  have a : ∑ v, mass (onDB (part B) *ᵥ (look L c v *ᵥ ψ)) ≤ 8 * μ * mass φ := by
    have e (v) : onDB (part B) *ᵥ (look L c v *ᵥ ψ) = onDB (part (New B n c)) *ᵥ (J S c v *ᵥ (G S Y L c *ᵥ ψ)) := by
      rw [look_eq, ← mulVec_mulVec]; exact ((r.cell _).cell _).part_eq
    simp only [e, Fintype.sum_sum_type]
    have a1 := read_le (c := c) (G S Y L c *ᵥ ψ) (New B n c)
    have a2 := fill_le (G S Y L c *ᵥ ψ) s
    have a3 := left_le L ψ s
    rw [mulVec_sub, part_zero fun z k => not_out B φ z k.1, sub_zero] at a3
    rw [mass_G] at a2
    have a4 : mass ψ ≤ mass φ := mass_part_le φ _
    nlinarith [mass_nonneg (S := regs S C Y) ψ]
  have d : ∑ v, mass (onDB (part B) *ᵥ (look L c v *ᵥ (onDB (part B) *ᵥ φ))) ≤ mass (onDB (part B) *ᵥ φ) :=
    (Finset.sum_le_sum fun v _ => mass_part_le _ B).trans
      (sum_mass_op (S := regs S C Y) (keeps_one (look_keeps L c)) _).le
  have a' := root_le (by linarith) a
  rw [root_eight] at a'
  conv_lhs => rw [part_split B φ]; simp only [mulVec_add]
  exact (sqrt_sum_mass_add_le (S := regs S C Y) _ _ _).trans (add_le_add (Real.sqrt_le_sqrt d) a')
theorem enter : Enter := by
  intro C T Q Y R S _ _ _ _ B n m μ L φ h hφ
  have h' : Scarce B n (max μ 0) := fun c D hD => ⟨(h c D hD).1, fun a b => ((h c D hD).2 a b).trans (le_max_left _ _)⟩
  have e : √(2 * μ) = √(2 * max μ 0) := by
    rcases le_total μ 0 with k | k
    · rw [max_eq_right k, mul_zero, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos (by linarith)]
    · rw [max_eq_left k]
  rw [e]
  exact ⟨fun l f hm => enter_query L h' (le_max_right _ _) hφ l f hm,
    fun c hm => enter_look L h' (le_max_right _ _) hφ c (by omega)⟩
end Quantum.Extract
